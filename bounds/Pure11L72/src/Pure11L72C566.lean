import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227649 : CertTree := (.conflictDup 0 5 6 10)
theorem t227649_ok : checkTreeNode 11 72 16 [3,1,7,13,9,5,15,2,10,6] [] [] t227649 = true := by
  decide +kernel
def t227648 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t227648_ok : checkTreeNode 11 72 16 [3,1,7,13,9,5,0,2,10,6] [15] [] t227648 = true := by
  decide +kernel
def t224247 : CertTree := (.branch false t227648 [(6,t227649)])
theorem t224247_ok : checkTreeNode 11 72 15 [3,1,7,13,9,5,0,2,10,6] [] [] t224247 = true := by
  dsimp only [t224247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227648_ok,t227649_ok]
  decide +kernel
def t216354 : CertTree := (.conflictDup 5 7 7 10)
theorem t216354_ok : checkTreeNode 11 72 14 [3,1,7,0,9,5,13,2,10,6] [] [] t216354 = true := by
  decide +kernel
def t216353 : CertTree := (.advance 4 6 t224247)
theorem t216353_ok : checkTreeNode 11 72 14 [3,1,7,13,9,5,0,2,10,6] [] [] t216353 = true := by
  dsimp only [t216353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224247_ok]
  decide +kernel
def t216352 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t216352_ok : checkTreeNode 11 72 14 [3,1,7,0,9,5,0,2,10,6] [13] [] t216352 = true := by
  decide +kernel
def t200121 : CertTree := (.branch false t216352 [(3,t216353),(6,t216354)])
theorem t200121_ok : checkTreeNode 11 72 13 [3,1,7,0,9,5,0,2,10,6] [] [] t200121 = true := by
  dsimp only [t200121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216352_ok,t216353_ok,t216354_ok]
  decide +kernel
def t200120 : CertTree := (.conflictDup 5 7 7 10)
theorem t200120_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,12,2,7,8] [] [] t200120 = true := by
  decide +kernel
def t200119 : CertTree := (.conflictDup 0 3 3 5)
theorem t200119_ok : checkTreeNode 11 72 13 [3,1,12,10,6,5,0,2,7,8] [] [] t200119 = true := by
  decide +kernel
def t200118 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200118_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,0,2,7,8] [12] [] t200118 = true := by
  decide +kernel
def t173014 : CertTree := (.advance 7 9 t200121)
theorem t173014_ok : checkTreeNode 11 72 12 [3,1,7,0,9,5,0,2,10,6] [] [] t173014 = true := by
  dsimp only [t173014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200121_ok]
  decide +kernel
def t173013 : CertTree := (.conflictDup 6 8 8 10)
theorem t173013_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,11,2,6,7] [] [] t173013 = true := by
  decide +kernel
def t173012 : CertTree := (.conflictDup 0 3 7 10)
theorem t173012_ok : checkTreeNode 11 72 12 [3,1,11,10,9,5,0,2,6,7] [] [] t173012 = true := by
  decide +kernel
def t173011 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173011_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,0,2,6,7] [11] [] t173011 = true := by
  decide +kernel
def t173010 : CertTree := (.branch false t200118 [(2,t200119),(6,t200120)])
theorem t173010_ok : checkTreeNode 11 72 12 [3,1,0,10,6,5,0,2,7,8] [] [] t173010 = true := by
  dsimp only [t173010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200118_ok,t200119_ok,t200120_ok]
  decide +kernel
def t138078 : CertTree := (.conflictDup 5 7 7 10)
theorem t138078_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,10,2,7,6] [] [] t138078 = true := by
  decide +kernel
def t138077 : CertTree := (.conflictDup 4 6 7 10)
theorem t138077_ok : checkTreeNode 11 72 11 [3,1,0,8,10,5,0,2,7,6] [] [] t138077 = true := by
  decide +kernel
def t138076 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t138076_ok : checkTreeNode 11 72 11 [3,1,10,8,0,5,0,2,7,6] [] [] t138076 = true := by
  decide +kernel
def t138075 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138075_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,0,2,7,6] [10] [] t138075 = true := by
  decide +kernel
def t138074 : CertTree := (.advance 0 3 t173014)
theorem t138074_ok : checkTreeNode 11 72 11 [3,1,7,0,9,5,0,2,10,6] [] [] t138074 = true := by
  dsimp only [t138074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173014_ok]
  decide +kernel
def t138073 : CertTree := (.dual 9 [(1,p 0x15292814938949868a41852082102),(1,p 0x4c94a02108)] [])
theorem t138073_ok : checkTreeNode 11 72 11 [3,1,7,0,9,5,10,2,0,6] [] [] t138073 = true := by
  decide +kernel
def t138072 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t138072_ok : checkTreeNode 11 72 11 [3,1,7,10,9,5,0,2,0,6] [] [] t138072 = true := by
  decide +kernel
def t138071 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138071_ok : checkTreeNode 11 72 11 [3,1,7,0,9,5,0,2,0,6] [10] [] t138071 = true := by
  decide +kernel
def t138070 : CertTree := (.conflictDup 5 7 7 10)
theorem t138070_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,10,2,6,7] [] [] t138070 = true := by
  decide +kernel
def t138069 : CertTree := (.branch false t173011 [(2,t173012),(6,t173013)])
theorem t138069_ok : checkTreeNode 11 72 11 [3,1,0,10,9,5,0,2,6,7] [] [] t138069 = true := by
  dsimp only [t138069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173011_ok,t173012_ok,t173013_ok]
  decide +kernel
def t138068 : CertTree := (.conflictDup 0 3 4 6)
theorem t138068_ok : checkTreeNode 11 72 11 [3,1,10,0,9,5,0,2,6,7] [] [] t138068 = true := by
  decide +kernel
def t138067 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138067_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,0,2,6,7] [10] [] t138067 = true := by
  decide +kernel
def t138066 : CertTree := (.conflictDup 5 7 7 10)
theorem t138066_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,10,2,6,7] [] [] t138066 = true := by
  decide +kernel
def t138065 : CertTree := (.conflictDup 4 6 7 10)
theorem t138065_ok : checkTreeNode 11 72 11 [3,1,0,9,10,5,0,2,6,7] [] [] t138065 = true := by
  decide +kernel
def t138064 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t138064_ok : checkTreeNode 11 72 11 [3,1,10,9,0,5,0,2,6,7] [] [] t138064 = true := by
  decide +kernel
def t138063 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138063_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,0,2,6,7] [10] [] t138063 = true := by
  decide +kernel
def t138062 : CertTree := (.conflictDup 5 7 8 10)
theorem t138062_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,10,2,6,9] [] [] t138062 = true := by
  decide +kernel
def t138061 : CertTree := (.conflictDup 3 5 7 10)
theorem t138061_ok : checkTreeNode 11 72 11 [3,1,0,10,7,5,0,2,6,9] [] [] t138061 = true := by
  decide +kernel
def t138060 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t138060_ok : checkTreeNode 11 72 11 [3,1,10,0,7,5,0,2,6,9] [] [] t138060 = true := by
  decide +kernel
def t138059 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138059_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,0,2,6,9] [10] [] t138059 = true := by
  decide +kernel
def t138058 : CertTree := (.conflictDup 0 3 7 9)
theorem t138058_ok : checkTreeNode 11 72 11 [3,1,8,0,6,5,0,2,10,7] [] [] t138058 = true := by
  decide +kernel
def t138057 : CertTree := (.conflictDup 0 3 6 8)
theorem t138057_ok : checkTreeNode 11 72 11 [3,1,8,0,6,5,10,2,0,7] [] [] t138057 = true := by
  decide +kernel
def t138056 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t138056_ok : checkTreeNode 11 72 11 [3,1,8,10,6,5,0,2,0,7] [] [] t138056 = true := by
  decide +kernel
def t138055 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138055_ok : checkTreeNode 11 72 11 [3,1,8,0,6,5,0,2,0,7] [10] [] t138055 = true := by
  decide +kernel
def t138054 : CertTree := (.conflictDup 5 7 8 10)
theorem t138054_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,10,2,7,8] [] [] t138054 = true := by
  decide +kernel
def t138053 : CertTree := (.advance 4 6 t173010)
theorem t138053_ok : checkTreeNode 11 72 11 [3,1,0,10,6,5,0,2,7,8] [] [] t138053 = true := by
  dsimp only [t138053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173010_ok]
  decide +kernel
def t138052 : CertTree := (.conflictDup 1 3 4 6)
theorem t138052_ok : checkTreeNode 11 72 11 [3,1,10,0,6,5,0,2,7,8] [] [] t138052 = true := by
  decide +kernel
def t138051 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138051_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,0,2,7,8] [10] [] t138051 = true := by
  decide +kernel
def t138050 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t138050_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,10,2,9,7] [] [] t138050 = true := by
  decide +kernel
def t138049 : CertTree := (.conflictDup 2 4 8 10)
theorem t138049_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,0,2,9,7] [] [] t138049 = true := by
  decide +kernel
def t138048 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138048_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,2,9,7] [10] [] t138048 = true := by
  decide +kernel
def t138047 : CertTree := (.conflictDup 5 7 8 10)
theorem t138047_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,10,2,7,8] [] [] t138047 = true := by
  decide +kernel
def t138046 : CertTree := (.conflictDup 4 6 8 10)
theorem t138046_ok : checkTreeNode 11 72 11 [3,1,0,6,10,5,0,2,7,8] [] [] t138046 = true := by
  decide +kernel
def t138045 : CertTree := (.conflictDup 1 4 7 10)
theorem t138045_ok : checkTreeNode 11 72 11 [3,1,10,6,0,5,0,2,7,8] [] [] t138045 = true := by
  decide +kernel
def t138044 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138044_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,0,2,7,8] [10] [] t138044 = true := by
  decide +kernel
def t99229 : CertTree := (.branch false t138075 [(2,t138076),(4,t138077),(6,t138078)])
theorem t99229_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,0,2,7,6] [] [] t99229 = true := by
  dsimp only [t99229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138075_ok,t138076_ok,t138077_ok,t138078_ok]
  decide +kernel
def t99228 : CertTree := (.conflictDup 5 7 8 10)
theorem t99228_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,9,2,8,6] [] [] t99228 = true := by
  decide +kernel
def t99227 : CertTree := (.conflictDup 3 5 7 10)
theorem t99227_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,0,2,8,6] [] [] t99227 = true := by
  decide +kernel
def t99226 : CertTree := (.conflictDup 1 3 7 9)
theorem t99226_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,0,2,8,6] [] [] t99226 = true := by
  decide +kernel
def t99225 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99225_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,2,8,6] [9] [] t99225 = true := by
  decide +kernel
def t99224 : CertTree := (.conflictDup 3 5 8 10)
theorem t99224_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,0,2,9,6] [] [] t99224 = true := by
  decide +kernel
def t99223 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c2c518820c2),(1,p 0x5494a04a4e1c318818c2)] [])
theorem t99223_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,9,2,0,6] [] [] t99223 = true := by
  decide +kernel
def t99222 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t99222_ok : checkTreeNode 11 72 10 [3,1,9,8,7,5,0,2,0,6] [] [] t99222 = true := by
  decide +kernel
def t99221 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99221_ok : checkTreeNode 11 72 10 [3,1,0,8,7,5,0,2,0,6] [9] [] t99221 = true := by
  decide +kernel
def t99220 : CertTree := (.conflictDup 5 7 8 10)
theorem t99220_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,9,2,8,6] [] [] t99220 = true := by
  decide +kernel
def t99219 : CertTree := (.conflictDup 4 6 8 10)
theorem t99219_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,0,2,8,6] [] [] t99219 = true := by
  decide +kernel
def t99218 : CertTree := (.conflictDup 2 4 7 10)
theorem t99218_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,0,2,8,6] [] [] t99218 = true := by
  decide +kernel
def t99217 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99217_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,2,8,6] [9] [] t99217 = true := by
  decide +kernel
def t99216 : CertTree := (.conflictDup 3 5 8 10)
theorem t99216_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,0,2,9,6] [] [] t99216 = true := by
  decide +kernel
def t99215 : CertTree := (.dual 10001 [(263,p 0xa94940a49c4a4c2c518820c2),(790,p 0xa94940a49c4a4c24418820c2),(526,p 0x54a4a04a4e24418820c2)] [])
theorem t99215_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,9,2,0,6] [] [] t99215 = true := by
  decide +kernel
def t99214 : CertTree := (.conflictDup 0 3 4 6)
theorem t99214_ok : checkTreeNode 11 72 10 [3,1,9,7,8,5,0,2,0,6] [] [] t99214 = true := by
  decide +kernel
def t99213 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99213_ok : checkTreeNode 11 72 10 [3,1,0,7,8,5,0,2,0,6] [9] [] t99213 = true := by
  decide +kernel
def t99212 : CertTree := (.conflictDup 0 3 7 9)
theorem t99212_ok : checkTreeNode 11 72 10 [3,1,7,0,0,5,0,2,9,6] [] [] t99212 = true := by
  decide +kernel
def t99211 : CertTree := (.conflictDup 0 3 6 8)
theorem t99211_ok : checkTreeNode 11 72 10 [3,1,7,0,0,5,9,2,0,6] [] [] t99211 = true := by
  decide +kernel
def t99210 : CertTree := (.branch false t138071 [(3,t138072),(6,t138073),(8,t138074)])
theorem t99210_ok : checkTreeNode 11 72 10 [3,1,7,0,9,5,0,2,0,6] [] [] t99210 = true := by
  dsimp only [t99210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138071_ok,t138072_ok,t138073_ok,t138074_ok]
  decide +kernel
def t99209 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t99209_ok : checkTreeNode 11 72 10 [3,1,7,9,0,5,0,2,0,6] [] [] t99209 = true := by
  decide +kernel
def t99208 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t99208_ok : checkTreeNode 11 72 10 [3,1,7,0,0,5,0,2,0,6] [9] [] t99208 = true := by
  decide +kernel
def t99207 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t99207_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,9,2,6,7] [] [] t99207 = true := by
  decide +kernel
def t99206 : CertTree := (.branch false t138067 [(2,t138068),(3,t138069),(6,t138070)])
theorem t99206_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,0,2,6,7] [] [] t99206 = true := by
  dsimp only [t99206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138067_ok,t138068_ok,t138069_ok,t138070_ok]
  decide +kernel
def t99205 : CertTree := (.branch false t138063 [(2,t138064),(4,t138065),(6,t138066)])
theorem t99205_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,0,2,6,7] [] [] t99205 = true := by
  dsimp only [t99205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138063_ok,t138064_ok,t138065_ok,t138066_ok]
  decide +kernel
def t99204 : CertTree := (.conflictDup 0 3 8 10)
theorem t99204_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,0,2,6,7] [] [] t99204 = true := by
  decide +kernel
def t99203 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t99203_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,0,2,6,7] [9] [] t99203 = true := by
  decide +kernel
def t99202 : CertTree := (.branch false t138059 [(2,t138060),(3,t138061),(6,t138062)])
theorem t99202_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,2,6,9] [] [] t99202 = true := by
  dsimp only [t99202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138059_ok,t138060_ok,t138061_ok,t138062_ok]
  decide +kernel
def t99201 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t99201_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,9,2,6,0] [] [] t99201 = true := by
  decide +kernel
def t99200 : CertTree := (.dual 9999 [(638,p 0xa94a48a520a94730939441c834618830c2),(213,p 0x54a52452904c939841ca34618828c2)] [])
theorem t99200_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,0,2,6,0] [] [] t99200 = true := by
  decide +kernel
def t99199 : CertTree := (.dual 5000 [(294,p 0xa94a48a520a94730839478c41852082902),(1765,p 0xa94a48739c2108)] [])
theorem t99199_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,0,2,6,0] [] [] t99199 = true := by
  decide +kernel
def t99198 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t99198_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,2,6,0] [9] [] t99198 = true := by
  decide +kernel
def t99197 : CertTree := (.conflictDup 4 6 6 8)
theorem t99197_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,9,2,8,7] [] [] t99197 = true := by
  decide +kernel
def t99196 : CertTree := (.conflictDup 3 5 8 10)
theorem t99196_ok : checkTreeNode 11 72 10 [3,1,0,9,6,5,0,2,8,7] [] [] t99196 = true := by
  decide +kernel
def t99195 : CertTree := (.conflictDup 1 3 7 9)
theorem t99195_ok : checkTreeNode 11 72 10 [3,1,9,0,6,5,0,2,8,7] [] [] t99195 = true := by
  decide +kernel
def t99194 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99194_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,0,2,8,7] [9] [] t99194 = true := by
  decide +kernel
def t99193 : CertTree := (.conflictDup 4 6 7 9)
theorem t99193_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,0,2,9,7] [] [] t99193 = true := by
  decide +kernel
def t99192 : CertTree := (.conflictDup 4 6 6 8)
theorem t99192_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,9,2,0,7] [] [] t99192 = true := by
  decide +kernel
def t99191 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t99191_ok : checkTreeNode 11 72 10 [3,1,9,8,6,5,0,2,0,7] [] [] t99191 = true := by
  decide +kernel
def t99190 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99190_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,0,2,0,7] [9] [] t99190 = true := by
  decide +kernel
def t99189 : CertTree := (.branch false t138055 [(3,t138056),(6,t138057),(8,t138058)])
theorem t99189_ok : checkTreeNode 11 72 10 [3,1,8,0,6,5,0,2,0,7] [] [] t99189 = true := by
  dsimp only [t99189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138055_ok,t138056_ok,t138057_ok,t138058_ok]
  decide +kernel
def t99188 : CertTree := (.branch false t138051 [(2,t138052),(3,t138053),(6,t138054)])
theorem t99188_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,0,2,7,8] [] [] t99188 = true := by
  dsimp only [t99188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138051_ok,t138052_ok,t138053_ok,t138054_ok]
  decide +kernel
def t99187 : CertTree := (.dual 10001 [(263,p 0x2239482c518820c2),(790,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t99187_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,9,2,8,7] [] [] t99187 = true := by
  decide +kernel
def t99186 : CertTree := (.conflictDup 3 5 8 10)
theorem t99186_ok : checkTreeNode 11 72 10 [3,1,0,6,9,5,0,2,8,7] [] [] t99186 = true := by
  decide +kernel
def t99185 : CertTree := (.conflictDup 2 4 8 10)
theorem t99185_ok : checkTreeNode 11 72 10 [3,1,9,6,0,5,0,2,8,7] [] [] t99185 = true := by
  decide +kernel
def t99184 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99184_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,0,2,8,7] [9] [] t99184 = true := by
  decide +kernel
def t99183 : CertTree := (.branch false t138048 [(2,t138049),(6,t138050)])
theorem t99183_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,0,2,9,7] [] [] t99183 = true := by
  dsimp only [t99183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138048_ok,t138049_ok,t138050_ok]
  decide +kernel
def t99182 : CertTree := (.conflictDup 3 5 5 7)
theorem t99182_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,9,2,0,7] [] [] t99182 = true := by
  decide +kernel
def t99181 : CertTree := (.conflictDup 0 3 4 6)
theorem t99181_ok : checkTreeNode 11 72 10 [3,1,9,6,8,5,0,2,0,7] [] [] t99181 = true := by
  decide +kernel
def t99180 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99180_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,0,2,0,7] [9] [] t99180 = true := by
  decide +kernel
def t99179 : CertTree := (.branch false t138044 [(2,t138045),(4,t138046),(6,t138047)])
theorem t99179_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,0,2,7,8] [] [] t99179 = true := by
  dsimp only [t99179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138044_ok,t138045_ok,t138046_ok,t138047_ok]
  decide +kernel
def t61101 : CertTree := (.conflictDup 5 7 8 10)
theorem t61101_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,8,2,7,6] [] [] t61101 = true := by
  decide +kernel
def t61100 : CertTree := (.conflictDup 4 6 8 10)
theorem t61100_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,0,2,7,6] [] [] t61100 = true := by
  decide +kernel
def t61099 : CertTree := (.advance 7 9 t99229)
theorem t61099_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,0,2,7,6] [] [] t61099 = true := by
  dsimp only [t61099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99229_ok]
  decide +kernel
def t61098 : CertTree := (.conflictDup 1 3 7 9)
theorem t61098_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,0,2,7,6] [] [] t61098 = true := by
  decide +kernel
def t61097 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61097_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,0,2,7,6] [8] [] t61097 = true := by
  decide +kernel
def t61096 : CertTree := (.branch false t99225 [(2,t99226),(3,t99227),(6,t99228)])
theorem t61096_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,2,8,6] [] [] t61096 = true := by
  dsimp only [t61096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99225_ok,t99226_ok,t99227_ok,t99228_ok]
  decide +kernel
def t61095 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t61095_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,8,2,0,6] [] [] t61095 = true := by
  decide +kernel
def t61094 : CertTree := (.branch false t99221 [(2,t99222),(6,t99223),(8,t99224)])
theorem t61094_ok : checkTreeNode 11 72 9 [3,1,0,8,7,5,0,2,0,6] [] [] t61094 = true := by
  dsimp only [t61094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99221_ok,t99222_ok,t99223_ok,t99224_ok]
  decide +kernel
def t61093 : CertTree := (.conflictDup 0 3 4 6)
theorem t61093_ok : checkTreeNode 11 72 9 [3,1,8,0,7,5,0,2,0,6] [] [] t61093 = true := by
  decide +kernel
def t61092 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61092_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,2,0,6] [8] [] t61092 = true := by
  decide +kernel
def t61091 : CertTree := (.branch false t99217 [(2,t99218),(4,t99219),(6,t99220)])
theorem t61091_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,0,2,8,6] [] [] t61091 = true := by
  dsimp only [t61091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99217_ok,t99218_ok,t99219_ok,t99220_ok]
  decide +kernel
def t61090 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61090_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,8,2,0,6] [] [] t61090 = true := by
  decide +kernel
def t61089 : CertTree := (.branch false t99213 [(2,t99214),(6,t99215),(8,t99216)])
theorem t61089_ok : checkTreeNode 11 72 9 [3,1,0,7,8,5,0,2,0,6] [] [] t61089 = true := by
  dsimp only [t61089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99213_ok,t99214_ok,t99215_ok,t99216_ok]
  decide +kernel
def t61088 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61088_ok : checkTreeNode 11 72 9 [3,1,8,7,0,5,0,2,0,6] [] [] t61088 = true := by
  decide +kernel
def t61087 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61087_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,0,2,0,6] [8] [] t61087 = true := by
  decide +kernel
def t61086 : CertTree := (.branch false t99208 [(3,t99209),(4,t99210),(6,t99211),(8,t99212)])
theorem t61086_ok : checkTreeNode 11 72 9 [3,1,7,0,0,5,0,2,0,6] [] [] t61086 = true := by
  dsimp only [t61086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99208_ok,t99209_ok,t99210_ok,t99211_ok,t99212_ok]
  decide +kernel
def t61085 : CertTree := (.branch false t99203 [(2,t99204),(3,t99205),(4,t99206),(6,t99207)])
theorem t61085_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,0,2,6,7] [] [] t61085 = true := by
  dsimp only [t61085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99203_ok,t99204_ok,t99205_ok,t99206_ok,t99207_ok]
  decide +kernel
def t61084 : CertTree := (.branch false t99198 [(2,t99199),(3,t99200),(6,t99201),(9,t99202)])
theorem t61084_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,2,6,0] [] [] t61084 = true := by
  dsimp only [t61084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99198_ok,t99199_ok,t99200_ok,t99201_ok,t99202_ok]
  decide +kernel
def t61083 : CertTree := (.branch false t99194 [(2,t99195),(3,t99196),(6,t99197)])
theorem t61083_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,2,8,7] [] [] t61083 = true := by
  dsimp only [t61083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99194_ok,t99195_ok,t99196_ok,t99197_ok]
  decide +kernel
def t61082 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t61082_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,8,2,0,7] [] [] t61082 = true := by
  decide +kernel
def t61081 : CertTree := (.branch false t99190 [(2,t99191),(6,t99192),(8,t99193)])
theorem t61081_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,0,2,0,7] [] [] t61081 = true := by
  dsimp only [t61081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99190_ok,t99191_ok,t99192_ok,t99193_ok]
  decide +kernel
def t61080 : CertTree := (.advance 1 3 t99189)
theorem t61080_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,0,2,0,7] [] [] t61080 = true := by
  dsimp only [t61080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99189_ok]
  decide +kernel
def t61079 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61079_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,2,0,7] [8] [] t61079 = true := by
  decide +kernel
def t61078 : CertTree := (.advance 7 9 t99188)
theorem t61078_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,2,7,8] [] [] t61078 = true := by
  dsimp only [t61078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99188_ok]
  decide +kernel
def t61077 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61077_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,8,2,7,0] [] [] t61077 = true := by
  decide +kernel
def t61076 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t61076_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,0,2,7,0] [] [] t61076 = true := by
  decide +kernel
def t61075 : CertTree := (.conflictDup 1 3 7 9)
theorem t61075_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,0,2,7,0] [] [] t61075 = true := by
  decide +kernel
def t61074 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t61074_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,2,7,0] [8] [] t61074 = true := by
  decide +kernel
def t61073 : CertTree := (.branch false t99184 [(2,t99185),(4,t99186),(6,t99187)])
theorem t61073_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,2,8,7] [] [] t61073 = true := by
  dsimp only [t61073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99184_ok,t99185_ok,t99186_ok,t99187_ok]
  decide +kernel
def t61072 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61072_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,8,2,0,7] [] [] t61072 = true := by
  decide +kernel
def t61071 : CertTree := (.branch false t99180 [(2,t99181),(6,t99182),(8,t99183)])
theorem t61071_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,0,2,0,7] [] [] t61071 = true := by
  dsimp only [t61071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99180_ok,t99181_ok,t99182_ok,t99183_ok]
  decide +kernel
def t61070 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61070_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,0,2,0,7] [] [] t61070 = true := by
  decide +kernel
def t61069 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61069_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,2,0,7] [8] [] t61069 = true := by
  decide +kernel
def t61068 : CertTree := (.advance 7 9 t99179)
theorem t61068_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,2,7,8] [] [] t61068 = true := by
  dsimp only [t61068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99179_ok]
  decide +kernel
def t61067 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61067_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,8,2,7,0] [] [] t61067 = true := by
  decide +kernel
def t61066 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t61066_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,0,2,7,0] [] [] t61066 = true := by
  decide +kernel
def t61065 : CertTree := (.conflictDup 1 3 7 9)
theorem t61065_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,0,2,7,0] [] [] t61065 = true := by
  decide +kernel
def t61064 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t61064_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,2,7,0] [8] [] t61064 = true := by
  decide +kernel
def t31199 : CertTree := (.branch false t61097 [(2,t61098),(3,t61099),(4,t61100),(6,t61101)])
theorem t31199_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,2,7,6] [] [] t31199 = true := by
  dsimp only [t31199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61097_ok,t61098_ok,t61099_ok,t61100_ok,t61101_ok]
  decide +kernel
def t31198 : CertTree := (.dual 20 [(2,p 0xa94940a49c4a4c44f24418820c2),(1,p 0x54a4a0524e44b24418820c2),(1,p 0x1648e18c4)] [])
theorem t31198_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,7,2,0,6] [] [] t31198 = true := by
  decide +kernel
def t31197 : CertTree := (.branch false t61092 [(2,t61093),(3,t61094),(6,t61095),(8,t61096)])
theorem t31197_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,0,2,0,6] [] [] t31197 = true := by
  dsimp only [t31197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61092_ok,t61093_ok,t61094_ok,t61095_ok,t61096_ok]
  decide +kernel
def t31196 : CertTree := (.branch false t61087 [(2,t61088),(4,t61089),(6,t61090),(8,t61091)])
theorem t31196_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,0,2,0,6] [] [] t31196 = true := by
  dsimp only [t31196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61087_ok,t61088_ok,t61089_ok,t61090_ok,t61091_ok]
  decide +kernel
def t31195 : CertTree := (.advance 1 3 t61086)
theorem t31195_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,0,2,0,6] [] [] t31195 = true := by
  dsimp only [t31195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61086_ok]
  decide +kernel
def t31194 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t31194_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,2,0,6] [7] [] t31194 = true := by
  decide +kernel
def t31193 : CertTree := (.advance 7 9 t61085)
theorem t31193_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,2,6,7] [] [] t31193 = true := by
  dsimp only [t31193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61085_ok]
  decide +kernel
def t31192 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31192_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,7,2,6,0] [] [] t31192 = true := by
  decide +kernel
def t31191 : CertTree := (.advance 7 9 t61084)
theorem t31191_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,0,2,6,0] [] [] t31191 = true := by
  dsimp only [t31191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61084_ok]
  decide +kernel
def t31190 : CertTree := (.dual 10002 [(714,p 0x15294914a41524e62231482c518820c2),(715,p 0x15294914a41320e61a314824418820c2),(1428,p 0xa528294a),(3572,p 0x5294)] [])
theorem t31190_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,0,2,6,0] [] [] t31190 = true := by
  decide +kernel
def t31189 : CertTree := (.conflictDup 1 3 7 9)
theorem t31189_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,0,2,6,0] [] [] t31189 = true := by
  decide +kernel
def t31188 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t31188_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,2,6,0] [7] [] t31188 = true := by
  decide +kernel
def t31187 : CertTree := (.branch false t61079 [(2,t61080),(3,t61081),(6,t61082),(8,t61083)])
theorem t31187_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,2,0,7] [] [] t31187 = true := by
  dsimp only [t31187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61079_ok,t61080_ok,t61081_ok,t61082_ok,t61083_ok]
  decide +kernel
def t31186 : CertTree := (.branch false t61074 [(2,t61075),(3,t61076),(6,t61077),(9,t61078)])
theorem t31186_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,2,7,0] [] [] t31186 = true := by
  dsimp only [t31186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61074_ok,t61075_ok,t61076_ok,t61077_ok,t61078_ok]
  decide +kernel
def t31185 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t31185_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,7,2,0,0] [] [] t31185 = true := by
  decide +kernel
def t31184 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31184_ok : checkTreeNode 11 72 8 [3,1,0,7,6,5,0,2,0,0] [] [] t31184 = true := by
  decide +kernel
def t31183 : CertTree := (.conflictDup 0 3 4 6)
theorem t31183_ok : checkTreeNode 11 72 8 [3,1,7,0,6,5,0,2,0,0] [] [] t31183 = true := by
  decide +kernel
def t31182 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t31182_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,2,0,0] [7] [] t31182 = true := by
  decide +kernel
def t31181 : CertTree := (.branch false t61069 [(2,t61070),(4,t61071),(6,t61072),(8,t61073)])
theorem t31181_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,2,0,7] [] [] t31181 = true := by
  dsimp only [t31181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61069_ok,t61070_ok,t61071_ok,t61072_ok,t61073_ok]
  decide +kernel
def t31180 : CertTree := (.branch false t61064 [(2,t61065),(4,t61066),(6,t61067),(9,t61068)])
theorem t31180_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,2,7,0] [] [] t31180 = true := by
  dsimp only [t31180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61064_ok,t61065_ok,t61066_ok,t61067_ok,t61068_ok]
  decide +kernel
def t31179 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t31179_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,7,2,0,0] [] [] t31179 = true := by
  decide +kernel
def t31178 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31178_ok : checkTreeNode 11 72 8 [3,1,0,6,7,5,0,2,0,0] [] [] t31178 = true := by
  decide +kernel
def t31177 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t31177_ok : checkTreeNode 11 72 8 [3,1,7,6,0,5,0,2,0,0] [] [] t31177 = true := by
  decide +kernel
def t31176 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t31176_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,2,0,0] [7] [] t31176 = true := by
  decide +kernel
def t13058 : CertTree := (.branch false t31194 [(2,t31195),(3,t31196),(4,t31197),(6,t31198),(8,t31199)])
theorem t13058_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,2,0,6] [] [] t13058 = true := by
  dsimp only [t13058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31194_ok,t31195_ok,t31196_ok,t31197_ok,t31198_ok,t31199_ok]
  decide +kernel
def t13057 : CertTree := (.branch false t31188 [(2,t31189),(3,t31190),(4,t31191),(6,t31192),(9,t31193)])
theorem t13057_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,2,6,0] [] [] t13057 = true := by
  dsimp only [t13057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31188_ok,t31189_ok,t31190_ok,t31191_ok,t31192_ok,t31193_ok]
  decide +kernel
def t13056 : CertTree := (.dual 9997 [(192,p 0x2aa94940a49c524c44f34518828c2),(577,p 0x2aa94940a49c524c44f24418820c2),(769,p 0x1554a4a04a4e44b24418820c2)] [])
theorem t13056_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,6,2,0,0] [] [] t13056 = true := by
  decide +kernel
def t13055 : CertTree := (.branch false t31182 [(2,t31183),(3,t31184),(6,t31185),(8,t31186),(9,t31187)])
theorem t13055_ok : checkTreeNode 11 72 7 [3,1,0,0,6,5,0,2,0,0] [] [] t13055 = true := by
  dsimp only [t13055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31182_ok,t31183_ok,t31184_ok,t31185_ok,t31186_ok,t31187_ok]
  decide +kernel
def t13054 : CertTree := (.branch false t31176 [(2,t31177),(4,t31178),(6,t31179),(8,t31180),(9,t31181)])
theorem t13054_ok : checkTreeNode 11 72 7 [3,1,0,6,0,5,0,2,0,0] [] [] t13054 = true := by
  dsimp only [t13054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31176_ok,t31177_ok,t31178_ok,t31179_ok,t31180_ok,t31181_ok]
  decide +kernel
def t13053 : CertTree := (.dual 10001 [(1667,p 0x2aa94941120e61a58841842082102),(1666,p 0xaa64a5020e71a2108),(1667,p 0xa528294a)] [])
theorem t13053_ok : checkTreeNode 11 72 7 [3,1,6,0,0,5,0,2,0,0] [] [] t13053 = true := by
  decide +kernel
def t13052 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t13052_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,2,0,0] [6] [] t13052 = true := by
  decide +kernel
def t4195 : CertTree := (.dual 10002 [(714,p 0x555292814939344d2c518820c2),(715,p 0x555292814939144b24418820c2),(714,p 0x152529162108)] [])
theorem t4195_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,5,2,0,0] [] [] t4195 = true := by
  decide +kernel
def t4194 : CertTree := (.branch false t13052 [(2,t13053),(3,t13054),(4,t13055),(6,t13056),(8,t13057),(9,t13058)])
theorem t4194_ok : checkTreeNode 11 72 6 [3,1,0,0,0,5,0,2,0,0] [] [] t4194 = true := by
  dsimp only [t4194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13052_ok,t13053_ok,t13054_ok,t13055_ok,t13056_ok,t13057_ok,t13058_ok]
  decide +kernel
end Pure11L72
