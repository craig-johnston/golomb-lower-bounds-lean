import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198851 : CertTree := (.conflictDup 6 8 8 11)
theorem t198851_ok : checkTreeNode 12 85 14 [2,1,0,9,7,10,13,5,6,8,4] [] [] t198851 = true := by
  decide +kernel
def t198850 : CertTree := (.conflictDup 1 3 8 10)
theorem t198850_ok : checkTreeNode 12 85 14 [2,1,13,9,7,10,0,5,6,8,4] [] [] t198850 = true := by
  decide +kernel
def t198849 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198849_ok : checkTreeNode 12 85 14 [2,1,0,9,7,10,0,5,6,8,4] [13] [] t198849 = true := by
  decide +kernel
def t180515 : CertTree := (.branch false t198849 [(2,t198850),(6,t198851)])
theorem t180515_ok : checkTreeNode 12 85 13 [2,1,0,9,7,10,0,5,6,8,4] [] [] t180515 = true := by
  dsimp only [t180515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198849_ok,t198850_ok,t198851_ok]
  decide +kernel
def t149068 : CertTree := (.advance 9 11 t180515)
theorem t149068_ok : checkTreeNode 12 85 12 [2,1,0,9,7,10,0,5,6,8,4] [] [] t149068 = true := by
  dsimp only [t149068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180515_ok]
  decide +kernel
def t109795 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t109795_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,10,5,6,8,4] [] [] t109795 = true := by
  decide +kernel
def t109794 : CertTree := (.advance 7 9 t149068)
theorem t109794_ok : checkTreeNode 12 85 11 [2,1,0,9,7,10,0,5,6,8,4] [] [] t109794 = true := by
  dsimp only [t109794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149068_ok]
  decide +kernel
def t109793 : CertTree := (.conflictDup 2 4 7 10)
theorem t109793_ok : checkTreeNode 12 85 11 [2,1,10,9,7,0,0,5,6,8,4] [] [] t109793 = true := by
  decide +kernel
def t109792 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109792_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,0,5,6,8,4] [10] [] t109792 = true := by
  decide +kernel
def t109791 : CertTree := (.conflictDup 3 5 8 10)
theorem t109791_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,5,6,10,4] [] [] t109791 = true := by
  decide +kernel
def t109790 : CertTree := (.conflictDup 4 6 6 8)
theorem t109790_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,10,5,6,0,4] [] [] t109790 = true := by
  decide +kernel
def t109789 : CertTree := (.conflictDup 1 3 7 9)
theorem t109789_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,0,5,6,0,4] [] [] t109789 = true := by
  decide +kernel
def t109788 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109788_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,5,6,0,4] [10] [] t109788 = true := by
  decide +kernel
def t109787 : CertTree := (.conflictDup 4 6 8 10)
theorem t109787_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,5,6,10,4] [] [] t109787 = true := by
  decide +kernel
def t109786 : CertTree := (.conflictDup 3 5 6 8)
theorem t109786_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,10,5,6,0,4] [] [] t109786 = true := by
  decide +kernel
def t109785 : CertTree := (.conflictDup 1 3 7 9)
theorem t109785_ok : checkTreeNode 12 85 11 [2,1,10,8,7,9,0,5,6,0,4] [] [] t109785 = true := by
  decide +kernel
def t109784 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109784_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,5,6,0,4] [10] [] t109784 = true := by
  decide +kernel
def t72039 : CertTree := (.conflictDup 6 8 8 10)
theorem t72039_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,9,5,6,8,4] [] [] t72039 = true := by
  decide +kernel
def t72038 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t72038_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,0,5,6,8,4] [] [] t72038 = true := by
  decide +kernel
def t72037 : CertTree := (.branch false t109792 [(2,t109793),(5,t109794),(6,t109795)])
theorem t72037_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,0,5,6,8,4] [] [] t72037 = true := by
  dsimp only [t72037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109792_ok,t109793_ok,t109794_ok,t109795_ok]
  decide +kernel
def t72036 : CertTree := (.conflictDup 0 3 9 11)
theorem t72036_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,0,5,6,8,4] [] [] t72036 = true := by
  decide +kernel
def t72035 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t72035_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,0,5,6,8,4] [9] [] t72035 = true := by
  decide +kernel
def t72034 : CertTree := (.conflictDup 4 6 8 10)
theorem t72034_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,5,6,9,4] [] [] t72034 = true := by
  decide +kernel
def t72033 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t72033_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,9,5,6,0,4] [] [] t72033 = true := by
  decide +kernel
def t72032 : CertTree := (.branch false t109788 [(2,t109789),(6,t109790),(9,t109791)])
theorem t72032_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,0,5,6,0,4] [] [] t72032 = true := by
  dsimp only [t72032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109788_ok,t109789_ok,t109790_ok,t109791_ok]
  decide +kernel
def t72031 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t72031_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,0,5,6,0,4] [] [] t72031 = true := by
  decide +kernel
def t72030 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t72030_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,5,6,0,4] [9] [] t72030 = true := by
  decide +kernel
def t72029 : CertTree := (.conflictDup 3 5 8 10)
theorem t72029_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,5,6,9,4] [] [] t72029 = true := by
  decide +kernel
def t72028 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t72028_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,9,5,6,0,4] [] [] t72028 = true := by
  decide +kernel
def t72027 : CertTree := (.branch false t109784 [(2,t109785),(6,t109786),(9,t109787)])
theorem t72027_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,0,5,6,0,4] [] [] t72027 = true := by
  dsimp only [t72027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109784_ok,t109785_ok,t109786_ok,t109787_ok]
  decide +kernel
def t72026 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t72026_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,0,5,6,0,4] [] [] t72026 = true := by
  decide +kernel
def t72025 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t72025_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,5,6,0,4] [9] [] t72025 = true := by
  decide +kernel
def t38667 : CertTree := (.branch false t72035 [(2,t72036),(3,t72037),(5,t72038),(6,t72039)])
theorem t38667_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,5,6,8,4] [] [] t38667 = true := by
  dsimp only [t38667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72035_ok,t72036_ok,t72037_ok,t72038_ok,t72039_ok]
  decide +kernel
def t38666 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38666_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,5,6,0,4] [] [] t38666 = true := by
  decide +kernel
def t38665 : CertTree := (.branch false t72030 [(2,t72031),(3,t72032),(6,t72033),(9,t72034)])
theorem t38665_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,5,6,0,4] [] [] t38665 = true := by
  dsimp only [t38665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72030_ok,t72031_ok,t72032_ok,t72033_ok,t72034_ok]
  decide +kernel
def t38664 : CertTree := (.branch false t72025 [(2,t72026),(5,t72027),(6,t72028),(9,t72029)])
theorem t38664_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,5,6,0,4] [] [] t38664 = true := by
  dsimp only [t38664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72025_ok,t72026_ok,t72027_ok,t72028_ok,t72029_ok]
  decide +kernel
def t38663 : CertTree := (.conflictDup 0 3 7 9)
theorem t38663_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,5,6,0,4] [] [] t38663 = true := by
  decide +kernel
def t38662 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t38662_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,5,6,0,4] [8] [] t38662 = true := by
  decide +kernel
def t19245 : CertTree := (.conflictDup 7 9 9 11)
theorem t19245_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,5,6,7,4] [] [] t19245 = true := by
  decide +kernel
def t19244 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19244_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,5,6,0,4] [] [] t19244 = true := by
  decide +kernel
def t19243 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3cd24418820c2)] [])
theorem t19243_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,5,6,0,4] [] [] t19243 = true := by
  decide +kernel
def t19242 : CertTree := (.branch false t38662 [(2,t38663),(3,t38664),(5,t38665),(6,t38666),(9,t38667)])
theorem t19242_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,5,6,0,4] [] [] t19242 = true := by
  dsimp only [t19242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38662_ok,t38663_ok,t38664_ok,t38665_ok,t38666_ok,t38667_ok]
  decide +kernel
def t19241 : CertTree := (.dual 10003 [(278,p 0x2e5a922d482e9a239482c518828c2),(278,p 0x2e5a922d482a9a239482c518828c2),(833,p 0x2e5a922d482689a314824418820c2),(833,p 0x294a1a294a)] [])
theorem t19241_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,5,6,0,4] [] [] t19241 = true := by
  decide +kernel
def t19240 : CertTree := (.dual 10000 [(526,p 0x2e5a922d482a9a268a41852082902),(1053,p 0x2e5a922d482689a58841842082102),(1579,p 0x1a294a)] [])
theorem t19240_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,5,6,0,4] [] [] t19240 = true := by
  decide +kernel
def t19239 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t19239_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,5,6,0,4] [7] [] t19239 = true := by
  decide +kernel
def t8882 : CertTree := (.branch false t19239 [(2,t19240),(3,t19241),(4,t19242),(5,t19243),(6,t19244),(9,t19245)])
theorem t8882_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,5,6,0,4] [] [] t8882 = true := by
  dsimp only [t8882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19239_ok,t19240_ok,t19241_ok,t19242_ok,t19243_ok,t19244_ok,t19245_ok]
  decide +kernel
end Pure12L85
