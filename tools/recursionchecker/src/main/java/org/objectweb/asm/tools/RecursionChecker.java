// ASM: a very small and fast Java bytecode manipulation framework
// Copyright (c) 2000-2011 INRIA, France Telecom
// All rights reserved.
//
// Redistribution and use in source and binary forms, with or without
// modification, are permitted provided that the following conditions
// are met:
// 1. Redistributions of source code must retain the above copyright
//    notice, this list of conditions and the following disclaimer.
// 2. Redistributions in binary form must reproduce the above copyright
//    notice, this list of conditions and the following disclaimer in the
//    documentation and/or other materials provided with the distribution.
// 3. Neither the name of the copyright holders nor the names of its
//    contributors may be used to endorse or promote products derived from
//    this software without specific prior written permission.
//
// THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
// AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
// IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
// ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
// LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
// CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
// SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
// INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
// CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
// ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF
// THE POSSIBILITY OF SUCH DAMAGE.
package org.objectweb.asm.tools;

import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.io.PrintWriter;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Deque;
import java.util.Enumeration;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Queue;
import java.util.Set;
import java.util.jar.JarEntry;
import java.util.jar.JarFile;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassVisitor;
import org.objectweb.asm.Label;
import org.objectweb.asm.MethodVisitor;
import org.objectweb.asm.Opcodes;

/**
 * A static analysis tool that inspects a JAR file and its classpath dependencies using the ASM
 * bytecode library. It builds a Class Hierarchy Analysis (CHA) call graph to detect self-recursion
 * and mutual recursion (including polymorphic/overridden method dispatches) and verifies that each
 * recursive call site in the primary JAR is preceded by a single line comment starting with "//
 * Recursion OK:".
 */
public final class RecursionChecker {

  /**
   * Inspects the primary JAR file for recursive and mutually recursive calls, verifying that
   * appropriate "// Recursion OK:" comments are present.
   *
   * @param jarFile the primary JAR file to analyze.
   * @param sourceDir the root directory containing the source code files.
   * @param printWriter the PrintWriter used to log analysis reports and violations.
   * @return true if all recursive/mutually recursive calls are commented, false otherwise.
   */
  public boolean checkRecursion(
      final File jarFile, final String sourceDir, final PrintWriter printWriter) {
    try {
      final Map<String, ClassInfo> classHierarchy = new HashMap<>();
      final List<RawCallSite> rawCallSites = new ArrayList<>();
      final Path sourceDirPath = Path.of(sourceDir);

      // Memoization cache for overriding methods
      final Map<MethodRef, Set<MethodRef>> overridingMethodsCache = new HashMap<>();

      final Queue<MethodRef> methodQueue = new LinkedList<>();
      final Set<MethodRef> analyzedMethods = new HashSet<>();

      // Step 1a: Parse primary JAR file, load class info, and seed initial methods.
      try (final JarFile primaryJar = new JarFile(jarFile)) {
        final Enumeration<JarEntry> entries = primaryJar.entries();
        while (entries.hasMoreElements()) {
          final JarEntry entry = entries.nextElement();
          final String entryName = entry.getName();
          if (entryName.endsWith(".class") && !entryName.endsWith("module-info.class")) {
            final String className = entryName.substring(0, entryName.length() - 6);
            if (className.equals("org/objectweb/asm/commons/InstructionAdapter")) {
              continue;
            }

            ClassReader reader;
            try (final InputStream inputStream = primaryJar.getInputStream(entry)) {
              reader = new ClassReader(inputStream);
            }

            // Load class metadata (hierarchy & declared methods list).
            final ClassInfo info = new ClassInfo(reader, sourceDirPath);
            classHierarchy.put(className, info);
            // Seed method queue with all methods declared in primary classes.
            methodQueue.addAll(info.declaredMethods);
          }
        }

        // Step 1b: Recursively analyze reachable methods and load required dependencies on-demand.
        while (!methodQueue.isEmpty()) {
          final MethodRef method = methodQueue.poll();
          if (!analyzedMethods.add(method)) {
            continue;
          }

          // Ensure owner class is loaded into classHierarchy.
          ensureClassLoaded(method.owner, classHierarchy, primaryJar);

          final ClassInfo ownerInfo = classHierarchy.get(method.owner);
          if (ownerInfo == null) {
            continue;
          }

          // Analyze only this specific method's bytecode instructions.
          final List<RawCallSite> methodCalls = new ArrayList<>();
          ownerInfo.reader.accept(new MethodExtractionVisitor(method, methodCalls), 0);
          rawCallSites.addAll(methodCalls);

          // For each call site, ensure target class/method is handled and enqueue new targets.
          for (final RawCallSite raw : methodCalls) {
            if (ignoreTarget(raw.target)) {
              continue;
            }

            ensureClassLoaded(raw.target.owner, classHierarchy, primaryJar);

            // If virtual or interface call, resolve via CHA and queue all potential targets.
            if (raw.opcode == Opcodes.INVOKEVIRTUAL || raw.opcode == Opcodes.INVOKEINTERFACE) {
              final Set<MethodRef> targets =
                  findOverridingMethods(raw.target, classHierarchy, overridingMethodsCache);
              for (final MethodRef target : targets) {
                if (!ignoreTarget(target) && !analyzedMethods.contains(target)) {
                  methodQueue.add(target);
                }
              }
            } else {
              if (!analyzedMethods.contains(raw.target)) {
                methodQueue.add(raw.target);
              }
            }
          }
        }
      }

      printWriter.println(
          "Analyzed "
              + analyzedMethods.size()
              + " reachable methods across "
              + classHierarchy.size()
              + " classes.");

      // Step 2: Resolve polymorphic calls using Class Hierarchy Analysis (CHA).
      final List<CallSite> resolvedCallSites =
          resolvePolymorphicCalls(rawCallSites, classHierarchy, overridingMethodsCache);

      // Step 3: Build call graph adjacency list (filtering out edges where a comment is present).
      final Map<MethodRef, Set<MethodRef>> adjacencyList = new HashMap<>();
      final Map<CallSite, Boolean> commentCache = new HashMap<>();

      for (final CallSite site : resolvedCallSites) {
        boolean hasComment = false;
        final ClassInfo callerInfo = classHierarchy.get(site.caller.owner);
        if (callerInfo != null && callerInfo.sourceLines != null) {
          hasComment = verifySourceComment(callerInfo.sourceLines, site.lineNumber);
        }
        commentCache.put(site, hasComment);

        if (!hasComment) {
          adjacencyList.computeIfAbsent(site.caller, key -> new HashSet<>()).add(site.callee);
        }
      }

      // Compute strongly connected components as a map from node to component ID.
      final Map<MethodRef, Integer> stronglyConnectedComponentsMap =
          computeStronglyConnectedComponents(adjacencyList);

      // Step 4: Verify comments for recursive call sites (restricted to primary JAR classes).
      boolean violationsFound = false;
      for (final CallSite site : resolvedCallSites) {
        final ClassInfo callerInfo = classHierarchy.get(site.caller.owner);
        if (callerInfo == null || callerInfo.sourcePath == null) {
          continue;
        }
        // ASM visit() methods often look recursive since they usually call the same method on a
        // delegate visitor. Most of the time this is not a real recursion. To avoid too many false
        // positive, we ignore these cases. The drawback is that we miss real recursion cases, such
        // as when a deprecated visit method has been deprecated and calls the new one (which can
        // also call the deprecated one in some cases).
        if (site.caller.isVisitorMethod(classHierarchy)
            && site.callee.isVisitorMethod(classHierarchy)) {
          continue;
        }

        if (callerInfo.sourceLines != null) {
          final Integer callerScc = stronglyConnectedComponentsMap.get(site.caller);
          final Integer calleeScc = stronglyConnectedComponentsMap.get(site.callee);

          // Check if call site caller and callee have the same component ID (recursive/mutually
          // recursive).
          if (callerScc != null && callerScc.equals(calleeScc)) {
            if (!commentCache.getOrDefault(site, false)) {
              printWriter.println(
                  "[VIOLATION] Missing '// Recursion OK:' comment at "
                      + callerInfo.sourcePath.getFileName()
                      + ":"
                      + site.lineNumber
                      + " in call from "
                      + site.caller
                      + " to "
                      + site.callee);
              violationsFound = true;
            }
          }
        }
      }

      if (violationsFound) {
        printWriter.flush();
        return false;
      } else {
        printWriter.println("All recursive and mutually recursive calls properly commented!");
        printWriter.flush();
        return true;
      }

    } catch (final IOException exception) {
      exception.printStackTrace(printWriter);
      printWriter.flush();
      return false;
    }
  }

  /**
   * Returns true if the given target should be ignored (no possible recursion). This avoids some
   * false positive cases.
   */
  private static boolean ignoreTarget(final MethodRef method) {
    if (method.owner.startsWith("[")) {
      return true;
    }
    // If an AssertionError is created this is usually to throw it. It is unlikely to be caught,
    // thus making further recursive calls unlikely too.
    return method.name.equals("<init>") && method.owner.equals("java/lang/AssertionError");
  }

  /** Ensures a class's ClassReader and metadata are loaded and stored in classHierarchy. */
  private static void ensureClassLoaded(
      final String className, final Map<String, ClassInfo> classHierarchy, final JarFile primaryJar)
      throws IOException {
    if (classHierarchy.containsKey(className)) {
      return;
    }

    ClassReader reader = null;

    // 1. Check primary JAR.
    final JarEntry entry = primaryJar.getJarEntry(className + ".class");
    if (entry != null) {
      try (final InputStream inputStream = primaryJar.getInputStream(entry)) {
        reader = new ClassReader(inputStream);
      }
    }

    // 2. Check system resource stream.
    if (reader == null) {
      try (final InputStream inputStream =
          RecursionChecker.class.getClassLoader().getResourceAsStream(className + ".class")) {
        if (inputStream != null) {
          reader = new ClassReader(inputStream);
        }
      }
    }

    if (reader != null) {
      final ClassInfo info = new ClassInfo(reader, null);
      classHierarchy.put(className, info);

      // Ensure superclass and interfaces are loaded for CHA hierarchy completeness.
      if (info.superName != null) {
        ensureClassLoaded(info.superName, classHierarchy, primaryJar);
      }
      for (final String interfaceName : info.interfaces) {
        ensureClassLoaded(interfaceName, classHierarchy, primaryJar);
      }
    } else {
      throw new IOException("Class not found " + className);
    }
  }

  /** Resolves virtual and interface method invocation instructions using CHA. */
  private static List<CallSite> resolvePolymorphicCalls(
      final List<RawCallSite> rawCalls,
      final Map<String, ClassInfo> hierarchy,
      final Map<MethodRef, Set<MethodRef>> overridingMethodsCache) {
    final List<CallSite> resolved = new ArrayList<>();
    for (final RawCallSite raw : rawCalls) {
      if (raw.opcode == Opcodes.INVOKEVIRTUAL || raw.opcode == Opcodes.INVOKEINTERFACE) {
        final Set<MethodRef> targets =
            findOverridingMethods(raw.target, hierarchy, overridingMethodsCache);
        for (final MethodRef target : targets) {
          resolved.add(new CallSite(raw.caller, target, raw.lineNumber));
        }
      } else {
        resolved.add(new CallSite(raw.caller, raw.target, raw.lineNumber));
      }
    }
    return resolved;
  }

  /**
   * Discovers all subclasses or implementers that declare an override of the base method
   * (memoized).
   */
  private static Set<MethodRef> findOverridingMethods(
      final MethodRef baseMethod,
      final Map<String, ClassInfo> hierarchy,
      final Map<MethodRef, Set<MethodRef>> overridingMethodsCache) {
    return overridingMethodsCache.computeIfAbsent(
        baseMethod, method -> findOverridingMethods(method, hierarchy));
  }

  /** Discovers all subclasses or implementers that declare an override of the base method. */
  private static Set<MethodRef> findOverridingMethods(
      final MethodRef baseMethod, final Map<String, ClassInfo> hierarchy) {
    final Set<MethodRef> matchingMethods = new HashSet<>();
    matchingMethods.add(baseMethod);

    final Queue<String> queue = new LinkedList<>();
    queue.add(baseMethod.owner);
    final Set<String> visited = new HashSet<>();

    while (!queue.isEmpty()) {
      final String current = queue.poll();
      if (!visited.add(current)) {
        continue;
      }

      final ClassInfo info = hierarchy.get(current);
      if (info != null) {
        final MethodRef candidate = new MethodRef(current, baseMethod.name, baseMethod.descriptor);
        if (info.declaredMethods.contains(candidate)) {
          matchingMethods.add(candidate);
        }
      }

      for (final Map.Entry<String, ClassInfo> entry : hierarchy.entrySet()) {
        final ClassInfo classInfo = entry.getValue();
        if ((classInfo.superName != null && classInfo.superName.equals(current))
            || (classInfo.interfaces != null && classInfo.interfaces.contains(current))) {
          queue.add(classInfo.name);
        }
      }
    }
    return matchingMethods;
  }

  /** Computes strongly connected components using Tarjan's algorithm. */
  private static Map<MethodRef, Integer> computeStronglyConnectedComponents(
      final Map<MethodRef, Set<MethodRef>> adjacencyList) {
    final Set<MethodRef> allNodes = new HashSet<>(adjacencyList.keySet());
    for (final Set<MethodRef> targets : adjacencyList.values()) {
      allNodes.addAll(targets);
    }

    final Map<MethodRef, Integer> ids = new HashMap<>();
    final Map<MethodRef, Integer> low = new HashMap<>();
    final Set<MethodRef> onStack = new HashSet<>();
    final Deque<MethodRef> stack = new ArrayDeque<>();
    final int[] time = {0};
    final int[] sccCount = {0};
    final Map<MethodRef, Integer> stronglyConnectedComponentsMap = new HashMap<>();

    for (final MethodRef node : allNodes) {
      if (!ids.containsKey(node)) {
        sccDfs(
            node,
            adjacencyList,
            ids,
            low,
            onStack,
            stack,
            time,
            sccCount,
            stronglyConnectedComponentsMap);
      }
    }
    return stronglyConnectedComponentsMap;
  }

  private static void sccDfs(
      final MethodRef nodeAt,
      final Map<MethodRef, Set<MethodRef>> adjacencyList,
      final Map<MethodRef, Integer> ids,
      final Map<MethodRef, Integer> low,
      final Set<MethodRef> onStack,
      final Deque<MethodRef> stack,
      final int[] time,
      final int[] sccCount,
      final Map<MethodRef, Integer> stronglyConnectedComponentsMap) {
    stack.push(nodeAt);
    onStack.add(nodeAt);
    final int id = time[0]++;
    ids.put(nodeAt, id);
    low.put(nodeAt, id);

    final Set<MethodRef> neighbors = adjacencyList.get(nodeAt);
    if (neighbors != null) {
      for (final MethodRef nodeTo : neighbors) {
        if (!ids.containsKey(nodeTo)) {
          sccDfs(
              nodeTo,
              adjacencyList,
              ids,
              low,
              onStack,
              stack,
              time,
              sccCount,
              stronglyConnectedComponentsMap);
          low.put(nodeAt, Math.min(low.get(nodeAt), low.get(nodeTo)));
        } else if (onStack.contains(nodeTo)) {
          low.put(nodeAt, Math.min(low.get(nodeAt), ids.get(nodeTo)));
        }
      }
    }

    if (low.get(nodeAt).equals(ids.get(nodeAt))) {
      for (MethodRef node = stack.pop(); ; node = stack.pop()) {
        onStack.remove(node);
        stronglyConnectedComponentsMap.put(node, sccCount[0]);
        if (node.equals(nodeAt)) {
          break;
        }
      }
      sccCount[0]++;
    }
  }

  private static boolean verifySourceComment(final List<String> lines, final int lineNumber) {
    if (lines == null || lines.isEmpty()) {
      return false;
    }

    for (int i = 1; i <= 2; ++i) {
      final int targetIndex = lineNumber - i - 1;
      if (targetIndex >= 0
          && targetIndex < lines.size()
          && lines.get(targetIndex).trim().startsWith("// Recursion OK:")) {
        return true;
      }
    }
    return false;
  }

  /** ASM ClassVisitor that visits ONLY the target method to extract its call instructions. */
  private static class MethodExtractionVisitor extends ClassVisitor {
    private final MethodRef targetMethod;
    private final List<RawCallSite> rawCallSites;
    private String currentClass;

    MethodExtractionVisitor(final MethodRef targetMethod, final List<RawCallSite> rawCallSites) {
      super(Opcodes.ASM9);
      this.targetMethod = targetMethod;
      this.rawCallSites = rawCallSites;
    }

    @Override
    public void visit(
        final int version,
        final int access,
        final String name,
        final String signature,
        final String superName,
        final String[] interfaces) {
      this.currentClass = name;
    }

    @Override
    public MethodVisitor visitMethod(
        final int access,
        final String name,
        final String descriptor,
        final String signature,
        final String[] exceptions) {
      if (currentClass.equals(targetMethod.owner)
          && name.equals(targetMethod.name)
          && descriptor.equals(targetMethod.descriptor)) {
        return new MethodAnalyzer(targetMethod, rawCallSites);
      }
      return null;
    }
  }

  /** ASM Method Visitor that tracks source code line numbers and method invocation instructions. */
  private static class MethodAnalyzer extends MethodVisitor {
    private final MethodRef currentMethod;
    private final List<RawCallSite> rawCallSites;
    private int currentLineNumber = -1;

    MethodAnalyzer(final MethodRef currentMethod, final List<RawCallSite> rawCallSites) {
      super(Opcodes.ASM9);
      this.currentMethod = currentMethod;
      this.rawCallSites = rawCallSites;
    }

    @Override
    public void visitLineNumber(final int line, final Label start) {
      this.currentLineNumber = line;
    }

    @Override
    public void visitMethodInsn(
        final int opcode,
        final String owner,
        final String name,
        final String descriptor,
        final boolean isInterface) {
      if (currentLineNumber != -1) {
        final MethodRef target = new MethodRef(owner, name, descriptor);
        rawCallSites.add(new RawCallSite(currentMethod, target, opcode, currentLineNumber));
      }
    }
  }

  private static class ClassInfo {
    // Cache of source file lines to prevent redundant file reads for inner classes.
    private static final Map<Path, List<String>> SOURCE_LINE_CACHE = new HashMap<>();

    final ClassReader reader;
    final String name;
    final String superName;
    final List<String> interfaces;
    final Set<MethodRef> declaredMethods;
    final Path sourcePath;
    final List<String> sourceLines;

    ClassInfo(final ClassReader reader, final Path sourceDirPath) {
      this.reader = reader;
      this.name = reader.getClassName();
      this.superName = reader.getSuperName();
      this.interfaces = Arrays.asList(reader.getInterfaces());

      this.declaredMethods = new HashSet<>();
      reader.accept(
          new ClassVisitor(Opcodes.ASM9) {
            @Override
            public MethodVisitor visitMethod(
                final int access,
                final String name,
                final String descriptor,
                final String signature,
                final String[] exceptions) {
              declaredMethods.add(new MethodRef(reader.getClassName(), name, descriptor));
              return null;
            }
          },
          ClassReader.SKIP_CODE | ClassReader.SKIP_DEBUG);

      if (sourceDirPath != null) {
        String sourceFileName = name;
        int innerClassNameIndex = sourceFileName.indexOf('$');
        if (innerClassNameIndex > 0) {
          sourceFileName = sourceFileName.substring(0, innerClassNameIndex);
        }
        sourcePath = sourceDirPath.resolve(sourceFileName + ".java");
        sourceLines =
            SOURCE_LINE_CACHE.computeIfAbsent(
                sourcePath,
                path -> {
                  try {
                    return Files.readAllLines(path);
                  } catch (IOException e) {
                    return Collections.emptyList();
                  }
                });
      } else {
        sourcePath = null;
        sourceLines = Collections.emptyList();
      }
    }
  }

  private static class CallSite {
    final MethodRef caller;
    final MethodRef callee;
    final int lineNumber;

    CallSite(final MethodRef caller, final MethodRef callee, final int lineNumber) {
      this.caller = caller;
      this.callee = callee;
      this.lineNumber = lineNumber;
    }
  }

  private static class RawCallSite {
    final MethodRef caller;
    final MethodRef target;
    final int opcode;
    final int lineNumber;

    RawCallSite(
        final MethodRef caller, final MethodRef target, final int opcode, final int lineNumber) {
      this.caller = caller;
      this.target = target;
      this.opcode = opcode;
      this.lineNumber = lineNumber;
    }
  }

  private static class MethodRef {
    final String owner;
    final String name;
    final String descriptor;

    MethodRef(final String owner, final String name, final String descriptor) {
      this.owner = owner;
      this.name = name;
      this.descriptor = descriptor;
    }

    boolean isVisitorMethod(final Map<String, ClassInfo> classHierarchy) {
      if (owner.startsWith("org/objectweb/asm/") && name.startsWith("visit")) {
        String currentOwner = owner;
        while (currentOwner != null) {
          if (currentOwner.endsWith("Visitor")) {
            return true;
          }
          ClassInfo currentClass = classHierarchy.get(currentOwner);
          currentOwner = currentClass == null ? null : currentClass.superName;
        }
      }
      return false;
    }

    @Override
    public boolean equals(final Object other) {
      if (this == other) {
        return true;
      }
      if (!(other instanceof MethodRef)) {
        return false;
      }
      final MethodRef methodRef = (MethodRef) other;
      return owner.equals(methodRef.owner)
          && name.equals(methodRef.name)
          && descriptor.equals(methodRef.descriptor);
    }

    @Override
    public int hashCode() {
      return Objects.hash(owner, name, descriptor);
    }

    @Override
    public String toString() {
      return owner + "." + name + descriptor;
    }
  }
}
