import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210335 : CertTree := (.conflictDup 3 5 7 9)
theorem t210335_ok : checkTreeNode 12 85 17 [1,4,0,10,8,7,6,16,2,9,3] [] [] t210335 = true := by
  decide +kernel
def t210334 : CertTree := (.conflictDup 0 3 4 7)
theorem t210334_ok : checkTreeNode 12 85 17 [1,4,16,10,8,7,6,0,2,9,3] [] [] t210334 = true := by
  decide +kernel
def t210333 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210333_ok : checkTreeNode 12 85 17 [1,4,0,10,8,7,6,0,2,9,3] [16] [] t210333 = true := by
  decide +kernel
def t208683 : CertTree := (.conflictDup 0 4 7 11)
theorem t208683_ok : checkTreeNode 12 85 16 [1,4,14,8,13,11,6,15,2,7,3] [] [] t208683 = true := by
  decide +kernel
def t208682 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208682_ok : checkTreeNode 12 85 16 [1,4,14,8,13,11,6,0,2,7,3] [15] [] t208682 = true := by
  decide +kernel
def t208681 : CertTree := (.branch false t210333 [(2,t210334),(7,t210335)])
theorem t208681_ok : checkTreeNode 12 85 16 [1,4,0,10,8,7,6,0,2,9,3] [] [] t208681 = true := by
  dsimp only [t208681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210333_ok,t210334_ok,t210335_ok]
  decide +kernel
def t208680 : CertTree := (.conflictDup 4 6 7 9)
theorem t208680_ok : checkTreeNode 12 85 16 [1,4,0,8,10,7,6,15,2,9,3] [] [] t208680 = true := by
  decide +kernel
def t208679 : CertTree := (.conflictDup 2 4 4 7)
theorem t208679_ok : checkTreeNode 12 85 16 [1,4,15,8,10,7,6,0,2,9,3] [] [] t208679 = true := by
  decide +kernel
def t208678 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208678_ok : checkTreeNode 12 85 16 [1,4,0,8,10,7,6,0,2,9,3] [15] [] t208678 = true := by
  decide +kernel
def t203053 : CertTree := (.conflictDup 2 5 6 11)
theorem t203053_ok : checkTreeNode 12 85 15 [1,4,13,11,8,0,6,14,2,7,3] [] [] t203053 = true := by
  decide +kernel
def t203052 : CertTree := (.conflictDup 1 4 4 7)
theorem t203052_ok : checkTreeNode 12 85 15 [1,4,13,11,8,14,6,0,2,7,3] [] [] t203052 = true := by
  decide +kernel
def t203051 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203051_ok : checkTreeNode 12 85 15 [1,4,13,11,8,0,6,0,2,7,3] [14] [] t203051 = true := by
  decide +kernel
def t203050 : CertTree := (.conflictDup 3 6 6 11)
theorem t203050_ok : checkTreeNode 12 85 15 [1,4,0,8,13,11,6,14,2,7,3] [] [] t203050 = true := by
  decide +kernel
def t203049 : CertTree := (.branch false t208682 [(7,t208683)])
theorem t203049_ok : checkTreeNode 12 85 15 [1,4,14,8,13,11,6,0,2,7,3] [] [] t203049 = true := by
  dsimp only [t203049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208682_ok,t208683_ok]
  decide +kernel
def t203048 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203048_ok : checkTreeNode 12 85 15 [1,4,0,8,13,11,6,0,2,7,3] [14] [] t203048 = true := by
  decide +kernel
def t203047 : CertTree := (.advance 4 6 t208681)
theorem t203047_ok : checkTreeNode 12 85 15 [1,4,0,10,8,7,6,0,2,9,3] [] [] t203047 = true := by
  dsimp only [t203047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208681_ok]
  decide +kernel
def t203046 : CertTree := (.branch false t208678 [(2,t208679),(7,t208680)])
theorem t203046_ok : checkTreeNode 12 85 15 [1,4,0,8,10,7,6,0,2,9,3] [] [] t203046 = true := by
  dsimp only [t203046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208678_ok,t208679_ok,t208680_ok]
  decide +kernel
def t203045 : CertTree := (.conflictDup 4 6 7 9)
theorem t203045_ok : checkTreeNode 12 85 15 [1,4,0,12,7,9,6,14,2,8,3] [] [] t203045 = true := by
  decide +kernel
def t203044 : CertTree := (.conflictDup 0 3 3 5)
theorem t203044_ok : checkTreeNode 12 85 15 [1,4,14,12,7,9,6,0,2,8,3] [] [] t203044 = true := by
  decide +kernel
def t203043 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203043_ok : checkTreeNode 12 85 15 [1,4,0,12,7,9,6,0,2,8,3] [14] [] t203043 = true := by
  decide +kernel
def t203042 : CertTree := (.conflictDup 3 5 7 9)
theorem t203042_ok : checkTreeNode 12 85 15 [1,4,0,9,7,12,6,14,2,8,3] [] [] t203042 = true := by
  decide +kernel
def t203041 : CertTree := (.conflictDup 1 3 5 7)
theorem t203041_ok : checkTreeNode 12 85 15 [1,4,14,9,7,12,6,0,2,8,3] [] [] t203041 = true := by
  decide +kernel
def t203040 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203040_ok : checkTreeNode 12 85 15 [1,4,0,9,7,12,6,0,2,8,3] [14] [] t203040 = true := by
  decide +kernel
def t203039 : CertTree := (.conflictDup 4 7 7 11)
theorem t203039_ok : checkTreeNode 12 85 15 [1,4,0,7,12,9,6,14,2,8,3] [] [] t203039 = true := by
  decide +kernel
def t203038 : CertTree := (.conflictDup 2 4 4 6)
theorem t203038_ok : checkTreeNode 12 85 15 [1,4,14,7,12,9,6,0,2,8,3] [] [] t203038 = true := by
  decide +kernel
def t203037 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203037_ok : checkTreeNode 12 85 15 [1,4,0,7,12,9,6,0,2,8,3] [14] [] t203037 = true := by
  decide +kernel
def t203036 : CertTree := (.conflictDup 0 4 7 10)
theorem t203036_ok : checkTreeNode 12 85 15 [1,4,12,7,0,9,6,14,2,8,3] [] [] t203036 = true := by
  decide +kernel
def t203035 : CertTree := (.conflictDup 1 4 4 6)
theorem t203035_ok : checkTreeNode 12 85 15 [1,4,12,7,14,9,6,0,2,8,3] [] [] t203035 = true := by
  decide +kernel
def t203034 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203034_ok : checkTreeNode 12 85 15 [1,4,12,7,0,9,6,0,2,8,3] [14] [] t203034 = true := by
  decide +kernel
def t203033 : CertTree := (.conflictDup 4 7 7 11)
theorem t203033_ok : checkTreeNode 12 85 15 [1,4,0,7,9,12,6,14,2,8,3] [] [] t203033 = true := by
  decide +kernel
def t203032 : CertTree := (.conflictDup 1 3 5 7)
theorem t203032_ok : checkTreeNode 12 85 15 [1,4,14,7,9,12,6,0,2,8,3] [] [] t203032 = true := by
  decide +kernel
def t203031 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203031_ok : checkTreeNode 12 85 15 [1,4,0,7,9,12,6,0,2,8,3] [14] [] t203031 = true := by
  decide +kernel
def t190049 : CertTree := (.conflictDup 3 5 6 8)
theorem t190049_ok : checkTreeNode 12 85 14 [1,4,0,11,8,0,6,13,2,7,3] [] [] t190049 = true := by
  decide +kernel
def t190048 : CertTree := (.conflictDup 3 5 5 7)
theorem t190048_ok : checkTreeNode 12 85 14 [1,4,0,11,8,13,6,0,2,7,3] [] [] t190048 = true := by
  decide +kernel
def t190047 : CertTree := (.branch false t203051 [(5,t203052),(7,t203053)])
theorem t190047_ok : checkTreeNode 12 85 14 [1,4,13,11,8,0,6,0,2,7,3] [] [] t190047 = true := by
  dsimp only [t190047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203051_ok,t203052_ok,t203053_ok]
  decide +kernel
def t190046 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t190046_ok : checkTreeNode 12 85 14 [1,4,0,11,8,0,6,0,2,7,3] [13] [] t190046 = true := by
  decide +kernel
def t190045 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t190045_ok : checkTreeNode 12 85 14 [1,4,0,8,0,11,6,13,2,7,3] [] [] t190045 = true := by
  decide +kernel
def t190044 : CertTree := (.branch false t203048 [(2,t203049),(7,t203050)])
theorem t190044_ok : checkTreeNode 12 85 14 [1,4,0,8,13,11,6,0,2,7,3] [] [] t190044 = true := by
  dsimp only [t190044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203048_ok,t203049_ok,t203050_ok]
  decide +kernel
def t190043 : CertTree := (.conflictDup 1 3 5 7)
theorem t190043_ok : checkTreeNode 12 85 14 [1,4,13,8,0,11,6,0,2,7,3] [] [] t190043 = true := by
  decide +kernel
def t190042 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190042_ok : checkTreeNode 12 85 14 [1,4,0,8,0,11,6,0,2,7,3] [13] [] t190042 = true := by
  decide +kernel
def t190041 : CertTree := (.conflictDup 3 5 6 8)
theorem t190041_ok : checkTreeNode 12 85 14 [1,4,0,8,11,0,6,13,2,7,3] [] [] t190041 = true := by
  decide +kernel
def t190040 : CertTree := (.conflictDup 3 5 5 7)
theorem t190040_ok : checkTreeNode 12 85 14 [1,4,0,8,11,13,6,0,2,7,3] [] [] t190040 = true := by
  decide +kernel
def t190039 : CertTree := (.dual 6 [(1,p 0x1725071e318a)] [])
theorem t190039_ok : checkTreeNode 12 85 14 [1,4,13,8,11,0,6,0,2,7,3] [] [] t190039 = true := by
  decide +kernel
def t190038 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t190038_ok : checkTreeNode 12 85 14 [1,4,0,8,11,0,6,0,2,7,3] [13] [] t190038 = true := by
  decide +kernel
def t190037 : CertTree := (.advance 8 11 t203047)
theorem t190037_ok : checkTreeNode 12 85 14 [1,4,0,10,8,7,6,0,2,9,3] [] [] t190037 = true := by
  dsimp only [t190037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203047_ok]
  decide +kernel
def t190036 : CertTree := (.advance 8 11 t203046)
theorem t190036_ok : checkTreeNode 12 85 14 [1,4,0,8,10,7,6,0,2,9,3] [] [] t190036 = true := by
  dsimp only [t190036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203046_ok]
  decide +kernel
def t190035 : CertTree := (.branch false t203043 [(2,t203044),(7,t203045)])
theorem t190035_ok : checkTreeNode 12 85 14 [1,4,0,12,7,9,6,0,2,8,3] [] [] t190035 = true := by
  dsimp only [t190035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203043_ok,t203044_ok,t203045_ok]
  decide +kernel
def t190034 : CertTree := (.branch false t203040 [(2,t203041),(7,t203042)])
theorem t190034_ok : checkTreeNode 12 85 14 [1,4,0,9,7,12,6,0,2,8,3] [] [] t190034 = true := by
  dsimp only [t190034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203040_ok,t203041_ok,t203042_ok]
  decide +kernel
def t190033 : CertTree := (.conflictDup 3 5 7 9)
theorem t190033_ok : checkTreeNode 12 85 14 [1,4,0,8,7,10,6,13,2,9,3] [] [] t190033 = true := by
  decide +kernel
def t190032 : CertTree := (.conflictDup 1 3 4 6)
theorem t190032_ok : checkTreeNode 12 85 14 [1,4,13,8,7,10,6,0,2,9,3] [] [] t190032 = true := by
  decide +kernel
def t190031 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190031_ok : checkTreeNode 12 85 14 [1,4,0,8,7,10,6,0,2,9,3] [13] [] t190031 = true := by
  decide +kernel
def t190030 : CertTree := (.branch false t203037 [(2,t203038),(7,t203039)])
theorem t190030_ok : checkTreeNode 12 85 14 [1,4,0,7,12,9,6,0,2,8,3] [] [] t190030 = true := by
  dsimp only [t190030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203037_ok,t203038_ok,t203039_ok]
  decide +kernel
def t190029 : CertTree := (.branch false t203034 [(4,t203035),(7,t203036)])
theorem t190029_ok : checkTreeNode 12 85 14 [1,4,12,7,0,9,6,0,2,8,3] [] [] t190029 = true := by
  dsimp only [t190029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203034_ok,t203035_ok,t203036_ok]
  decide +kernel
def t190028 : CertTree := (.branch false t203031 [(2,t203032),(7,t203033)])
theorem t190028_ok : checkTreeNode 12 85 14 [1,4,0,7,9,12,6,0,2,8,3] [] [] t190028 = true := by
  dsimp only [t190028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203031_ok,t203032_ok,t203033_ok]
  decide +kernel
def t190027 : CertTree := (.conflictDup 4 7 7 10)
theorem t190027_ok : checkTreeNode 12 85 14 [1,4,0,7,8,10,6,13,2,9,3] [] [] t190027 = true := by
  decide +kernel
def t190026 : CertTree := (.conflictDup 1 4 4 7)
theorem t190026_ok : checkTreeNode 12 85 14 [1,4,13,7,8,10,6,0,2,9,3] [] [] t190026 = true := by
  decide +kernel
def t190025 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190025_ok : checkTreeNode 12 85 14 [1,4,0,7,8,10,6,0,2,9,3] [13] [] t190025 = true := by
  decide +kernel
def t164060 : CertTree := (.branch false t190046 [(2,t190047),(5,t190048),(7,t190049)])
theorem t164060_ok : checkTreeNode 12 85 13 [1,4,0,11,8,0,6,0,2,7,3] [] [] t164060 = true := by
  dsimp only [t164060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190046_ok,t190047_ok,t190048_ok,t190049_ok]
  decide +kernel
def t164059 : CertTree := (.branch false t190042 [(2,t190043),(4,t190044),(7,t190045)])
theorem t164059_ok : checkTreeNode 12 85 13 [1,4,0,8,0,11,6,0,2,7,3] [] [] t164059 = true := by
  dsimp only [t164059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190042_ok,t190043_ok,t190044_ok,t190045_ok]
  decide +kernel
def t164058 : CertTree := (.branch false t190038 [(2,t190039),(5,t190040),(7,t190041)])
theorem t164058_ok : checkTreeNode 12 85 13 [1,4,0,8,11,0,6,0,2,7,3] [] [] t164058 = true := by
  dsimp only [t164058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190038_ok,t190039_ok,t190040_ok,t190041_ok]
  decide +kernel
def t164057 : CertTree := (.advance 5 7 t190037)
theorem t164057_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,6,0,2,9,3] [] [] t164057 = true := by
  dsimp only [t164057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190037_ok]
  decide +kernel
def t164056 : CertTree := (.advance 5 7 t190036)
theorem t164056_ok : checkTreeNode 12 85 13 [1,4,0,8,10,7,6,0,2,9,3] [] [] t164056 = true := by
  dsimp only [t164056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190036_ok]
  decide +kernel
def t164055 : CertTree := (.conflictDup 4 7 7 10)
theorem t164055_ok : checkTreeNode 12 85 13 [1,4,0,0,7,9,6,12,2,8,3] [] [] t164055 = true := by
  decide +kernel
def t164054 : CertTree := (.advance 8 11 t190035)
theorem t164054_ok : checkTreeNode 12 85 13 [1,4,0,12,7,9,6,0,2,8,3] [] [] t164054 = true := by
  dsimp only [t164054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190035_ok]
  decide +kernel
def t164053 : CertTree := (.conflictDup 1 3 4 6)
theorem t164053_ok : checkTreeNode 12 85 13 [1,4,12,0,7,9,6,0,2,8,3] [] [] t164053 = true := by
  decide +kernel
def t164052 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t164052_ok : checkTreeNode 12 85 13 [1,4,0,0,7,9,6,0,2,8,3] [12] [] t164052 = true := by
  decide +kernel
def t164051 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t164051_ok : checkTreeNode 12 85 13 [1,4,0,9,7,0,6,12,2,8,3] [] [] t164051 = true := by
  decide +kernel
def t164050 : CertTree := (.advance 8 11 t190034)
theorem t164050_ok : checkTreeNode 12 85 13 [1,4,0,9,7,12,6,0,2,8,3] [] [] t164050 = true := by
  dsimp only [t164050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190034_ok]
  decide +kernel
def t164049 : CertTree := (.conflictDup 1 3 3 5)
theorem t164049_ok : checkTreeNode 12 85 13 [1,4,12,9,7,0,6,0,2,8,3] [] [] t164049 = true := by
  decide +kernel
def t164048 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164048_ok : checkTreeNode 12 85 13 [1,4,0,9,7,0,6,0,2,8,3] [12] [] t164048 = true := by
  decide +kernel
def t164047 : CertTree := (.branch false t190031 [(2,t190032),(7,t190033)])
theorem t164047_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,6,0,2,9,3] [] [] t164047 = true := by
  dsimp only [t164047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190031_ok,t190032_ok,t190033_ok]
  decide +kernel
def t164046 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164046_ok : checkTreeNode 12 85 13 [1,4,0,7,0,9,6,12,2,8,3] [] [] t164046 = true := by
  decide +kernel
def t164045 : CertTree := (.advance 8 11 t190030)
theorem t164045_ok : checkTreeNode 12 85 13 [1,4,0,7,12,9,6,0,2,8,3] [] [] t164045 = true := by
  dsimp only [t164045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190030_ok]
  decide +kernel
def t164044 : CertTree := (.advance 8 11 t190029)
theorem t164044_ok : checkTreeNode 12 85 13 [1,4,12,7,0,9,6,0,2,8,3] [] [] t164044 = true := by
  dsimp only [t164044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190029_ok]
  decide +kernel
def t164043 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164043_ok : checkTreeNode 12 85 13 [1,4,0,7,0,9,6,0,2,8,3] [12] [] t164043 = true := by
  decide +kernel
def t164042 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t164042_ok : checkTreeNode 12 85 13 [1,4,0,7,9,0,6,12,2,8,3] [] [] t164042 = true := by
  decide +kernel
def t164041 : CertTree := (.advance 8 11 t190028)
theorem t164041_ok : checkTreeNode 12 85 13 [1,4,0,7,9,12,6,0,2,8,3] [] [] t164041 = true := by
  dsimp only [t164041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190028_ok]
  decide +kernel
def t164040 : CertTree := (.conflictDup 1 3 3 5)
theorem t164040_ok : checkTreeNode 12 85 13 [1,4,12,7,9,0,6,0,2,8,3] [] [] t164040 = true := by
  decide +kernel
def t164039 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164039_ok : checkTreeNode 12 85 13 [1,4,0,7,9,0,6,0,2,8,3] [12] [] t164039 = true := by
  decide +kernel
def t164038 : CertTree := (.branch false t190025 [(2,t190026),(7,t190027)])
theorem t164038_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,6,0,2,9,3] [] [] t164038 = true := by
  dsimp only [t164038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190025_ok,t190026_ok,t190027_ok]
  decide +kernel
def t126618 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126618_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,6,11,2,7,3] [] [] t126618 = true := by
  decide +kernel
def t126617 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t126617_ok : checkTreeNode 12 85 12 [1,4,0,0,8,11,6,0,2,7,3] [] [] t126617 = true := by
  decide +kernel
def t126616 : CertTree := (.advance 8 11 t164060)
theorem t126616_ok : checkTreeNode 12 85 12 [1,4,0,11,8,0,6,0,2,7,3] [] [] t126616 = true := by
  dsimp only [t126616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164060_ok]
  decide +kernel
def t126615 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126615_ok : checkTreeNode 12 85 12 [1,4,11,0,8,0,6,0,2,7,3] [] [] t126615 = true := by
  decide +kernel
def t126614 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t126614_ok : checkTreeNode 12 85 12 [1,4,0,0,8,0,6,0,2,7,3] [11] [] t126614 = true := by
  decide +kernel
def t126613 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126613_ok : checkTreeNode 12 85 12 [1,4,0,8,0,0,6,11,2,7,3] [] [] t126613 = true := by
  decide +kernel
def t126612 : CertTree := (.advance 8 11 t164059)
theorem t126612_ok : checkTreeNode 12 85 12 [1,4,0,8,0,11,6,0,2,7,3] [] [] t126612 = true := by
  dsimp only [t126612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164059_ok]
  decide +kernel
def t126611 : CertTree := (.advance 8 11 t164058)
theorem t126611_ok : checkTreeNode 12 85 12 [1,4,0,8,11,0,6,0,2,7,3] [] [] t126611 = true := by
  dsimp only [t126611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164058_ok]
  decide +kernel
def t126610 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t126610_ok : checkTreeNode 12 85 12 [1,4,11,8,0,0,6,0,2,7,3] [] [] t126610 = true := by
  decide +kernel
def t126609 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t126609_ok : checkTreeNode 12 85 12 [1,4,0,8,0,0,6,0,2,7,3] [11] [] t126609 = true := by
  decide +kernel
def t126608 : CertTree := (.advance 9 11 t164057)
theorem t126608_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,6,0,2,9,3] [] [] t126608 = true := by
  dsimp only [t126608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164057_ok]
  decide +kernel
def t126607 : CertTree := (.advance 9 11 t164056)
theorem t126607_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,6,0,2,9,3] [] [] t126607 = true := by
  dsimp only [t126607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164056_ok]
  decide +kernel
def t126606 : CertTree := (.branch false t164052 [(2,t164053),(3,t164054),(7,t164055)])
theorem t126606_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,6,0,2,8,3] [] [] t126606 = true := by
  dsimp only [t126606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164052_ok,t164053_ok,t164054_ok,t164055_ok]
  decide +kernel
def t126605 : CertTree := (.branch false t164048 [(2,t164049),(5,t164050),(7,t164051)])
theorem t126605_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,6,0,2,8,3] [] [] t126605 = true := by
  dsimp only [t126605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164048_ok,t164049_ok,t164050_ok,t164051_ok]
  decide +kernel
def t126604 : CertTree := (.advance 9 11 t164047)
theorem t126604_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,6,0,2,9,3] [] [] t126604 = true := by
  dsimp only [t126604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164047_ok]
  decide +kernel
def t126603 : CertTree := (.branch false t164043 [(2,t164044),(4,t164045),(7,t164046)])
theorem t126603_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,6,0,2,8,3] [] [] t126603 = true := by
  dsimp only [t126603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164043_ok,t164044_ok,t164045_ok,t164046_ok]
  decide +kernel
def t126602 : CertTree := (.branch false t164039 [(2,t164040),(5,t164041),(7,t164042)])
theorem t126602_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,6,0,2,8,3] [] [] t126602 = true := by
  dsimp only [t126602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164039_ok,t164040_ok,t164041_ok,t164042_ok]
  decide +kernel
def t126601 : CertTree := (.conflictDup 7 9 9 11)
theorem t126601_ok : checkTreeNode 12 85 12 [1,4,0,7,9,8,6,11,2,10,3] [] [] t126601 = true := by
  decide +kernel
def t126600 : CertTree := (.conflictDup 1 3 8 11)
theorem t126600_ok : checkTreeNode 12 85 12 [1,4,11,7,9,8,6,0,2,10,3] [] [] t126600 = true := by
  decide +kernel
def t126599 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t126599_ok : checkTreeNode 12 85 12 [1,4,0,7,9,8,6,0,2,10,3] [11] [] t126599 = true := by
  decide +kernel
def t126598 : CertTree := (.advance 9 11 t164038)
theorem t126598_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,6,0,2,9,3] [] [] t126598 = true := by
  dsimp only [t126598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164038_ok]
  decide +kernel
def t89716 : CertTree := (.branch false t126614 [(2,t126615),(3,t126616),(5,t126617),(7,t126618)])
theorem t89716_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,6,0,2,7,3] [] [] t89716 = true := by
  dsimp only [t89716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126614_ok,t126615_ok,t126616_ok,t126617_ok,t126618_ok]
  decide +kernel
def t89715 : CertTree := (.branch false t126609 [(2,t126610),(4,t126611),(5,t126612),(7,t126613)])
theorem t89715_ok : checkTreeNode 12 85 11 [1,4,0,8,0,0,6,0,2,7,3] [] [] t89715 = true := by
  dsimp only [t89715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126609_ok,t126610_ok,t126611_ok,t126612_ok,t126613_ok]
  decide +kernel
def t89714 : CertTree := (.conflictDup 7 9 9 11)
theorem t89714_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,6,10,2,9,3] [] [] t89714 = true := by
  decide +kernel
def t89713 : CertTree := (.advance 8 10 t126608)
theorem t89713_ok : checkTreeNode 12 85 11 [1,4,0,10,8,7,6,0,2,9,3] [] [] t89713 = true := by
  dsimp only [t89713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126608_ok]
  decide +kernel
def t89712 : CertTree := (.conflictDup 1 3 8 11)
theorem t89712_ok : checkTreeNode 12 85 11 [1,4,10,0,8,7,6,0,2,9,3] [] [] t89712 = true := by
  decide +kernel
def t89711 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t89711_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,6,0,2,9,3] [10] [] t89711 = true := by
  decide +kernel
def t89710 : CertTree := (.conflictDup 5 7 9 11)
theorem t89710_ok : checkTreeNode 12 85 11 [1,4,0,9,8,7,6,0,2,10,3] [] [] t89710 = true := by
  decide +kernel
def t89709 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89709_ok : checkTreeNode 12 85 11 [1,4,0,9,8,7,6,10,2,0,3] [] [] t89709 = true := by
  decide +kernel
def t89708 : CertTree := (.conflictDup 0 3 4 6)
theorem t89708_ok : checkTreeNode 12 85 11 [1,4,10,9,8,7,6,0,2,0,3] [] [] t89708 = true := by
  decide +kernel
def t89707 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89707_ok : checkTreeNode 12 85 11 [1,4,0,9,8,7,6,0,2,0,3] [10] [] t89707 = true := by
  decide +kernel
def t89706 : CertTree := (.conflictDup 7 9 9 11)
theorem t89706_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,6,10,2,9,3] [] [] t89706 = true := by
  decide +kernel
def t89705 : CertTree := (.advance 8 10 t126607)
theorem t89705_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,6,0,2,9,3] [] [] t89705 = true := by
  dsimp only [t89705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126607_ok]
  decide +kernel
def t89704 : CertTree := (.conflictDup 1 3 8 11)
theorem t89704_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,6,0,2,9,3] [] [] t89704 = true := by
  decide +kernel
def t89703 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89703_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,6,0,2,9,3] [10] [] t89703 = true := by
  decide +kernel
def t89702 : CertTree := (.conflictDup 5 7 9 11)
theorem t89702_ok : checkTreeNode 12 85 11 [1,4,0,8,9,7,6,0,2,10,3] [] [] t89702 = true := by
  decide +kernel
def t89701 : CertTree := (.conflictDup 4 6 6 8)
theorem t89701_ok : checkTreeNode 12 85 11 [1,4,0,8,9,7,6,10,2,0,3] [] [] t89701 = true := by
  decide +kernel
def t89700 : CertTree := (.conflictDup 1 4 4 7)
theorem t89700_ok : checkTreeNode 12 85 11 [1,4,10,8,9,7,6,0,2,0,3] [] [] t89700 = true := by
  decide +kernel
def t89699 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89699_ok : checkTreeNode 12 85 11 [1,4,0,8,9,7,6,0,2,0,3] [10] [] t89699 = true := by
  decide +kernel
def t89698 : CertTree := (.advance 9 11 t126606)
theorem t89698_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,6,0,2,8,3] [] [] t89698 = true := by
  dsimp only [t89698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126606_ok]
  decide +kernel
def t89697 : CertTree := (.advance 9 11 t126605)
theorem t89697_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,6,0,2,8,3] [] [] t89697 = true := by
  dsimp only [t89697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126605_ok]
  decide +kernel
def t89696 : CertTree := (.conflictDup 4 6 8 11)
theorem t89696_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,6,0,2,10,3] [] [] t89696 = true := by
  decide +kernel
def t89695 : CertTree := (.conflictDup 3 5 6 8)
theorem t89695_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,6,10,2,0,3] [] [] t89695 = true := by
  decide +kernel
def t89694 : CertTree := (.conflictDup 1 3 5 7)
theorem t89694_ok : checkTreeNode 12 85 11 [1,4,10,9,7,8,6,0,2,0,3] [] [] t89694 = true := by
  decide +kernel
def t89693 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89693_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,6,0,2,0,3] [10] [] t89693 = true := by
  decide +kernel
def t89692 : CertTree := (.conflictDup 7 9 9 11)
theorem t89692_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,6,10,2,9,3] [] [] t89692 = true := by
  decide +kernel
def t89691 : CertTree := (.advance 8 10 t126604)
theorem t89691_ok : checkTreeNode 12 85 11 [1,4,0,8,7,10,6,0,2,9,3] [] [] t89691 = true := by
  dsimp only [t89691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126604_ok]
  decide +kernel
def t89690 : CertTree := (.conflictDup 1 3 8 11)
theorem t89690_ok : checkTreeNode 12 85 11 [1,4,10,8,7,0,6,0,2,9,3] [] [] t89690 = true := by
  decide +kernel
def t89689 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89689_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,6,0,2,9,3] [10] [] t89689 = true := by
  decide +kernel
def t89688 : CertTree := (.conflictDup 0 3 9 11)
theorem t89688_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,6,0,2,10,3] [] [] t89688 = true := by
  decide +kernel
def t89687 : CertTree := (.conflictDup 1 3 7 9)
theorem t89687_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,6,10,2,0,3] [] [] t89687 = true := by
  decide +kernel
def t89686 : CertTree := (.conflictDup 1 4 4 7)
theorem t89686_ok : checkTreeNode 12 85 11 [1,4,8,10,7,9,6,0,2,0,3] [] [] t89686 = true := by
  decide +kernel
def t89685 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89685_ok : checkTreeNode 12 85 11 [1,4,8,0,7,9,6,0,2,0,3] [10] [] t89685 = true := by
  decide +kernel
def t89684 : CertTree := (.advance 9 11 t126603)
theorem t89684_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,6,0,2,8,3] [] [] t89684 = true := by
  dsimp only [t89684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126603_ok]
  decide +kernel
def t89683 : CertTree := (.advance 9 11 t126602)
theorem t89683_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,6,0,2,8,3] [] [] t89683 = true := by
  dsimp only [t89683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126602_ok]
  decide +kernel
def t89682 : CertTree := (.branch false t126599 [(2,t126600),(7,t126601)])
theorem t89682_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,6,0,2,10,3] [] [] t89682 = true := by
  dsimp only [t89682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126599_ok,t126600_ok,t126601_ok]
  decide +kernel
def t89681 : CertTree := (.conflictDup 3 5 6 8)
theorem t89681_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,6,10,2,0,3] [] [] t89681 = true := by
  decide +kernel
def t89680 : CertTree := (.conflictDup 1 3 5 7)
theorem t89680_ok : checkTreeNode 12 85 11 [1,4,10,7,9,8,6,0,2,0,3] [] [] t89680 = true := by
  decide +kernel
def t89679 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89679_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,6,0,2,0,3] [10] [] t89679 = true := by
  decide +kernel
def t89678 : CertTree := (.conflictDup 7 9 9 11)
theorem t89678_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,6,10,2,9,3] [] [] t89678 = true := by
  decide +kernel
def t89677 : CertTree := (.advance 8 10 t126598)
theorem t89677_ok : checkTreeNode 12 85 11 [1,4,0,7,8,10,6,0,2,9,3] [] [] t89677 = true := by
  dsimp only [t89677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126598_ok]
  decide +kernel
def t89676 : CertTree := (.conflictDup 1 3 8 11)
theorem t89676_ok : checkTreeNode 12 85 11 [1,4,10,7,8,0,6,0,2,9,3] [] [] t89676 = true := by
  decide +kernel
def t89675 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89675_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,6,0,2,9,3] [10] [] t89675 = true := by
  decide +kernel
def t89674 : CertTree := (.conflictDup 0 3 8 10)
theorem t89674_ok : checkTreeNode 12 85 11 [1,4,7,0,9,8,6,0,2,10,3] [] [] t89674 = true := by
  decide +kernel
def t89673 : CertTree := (.conflictDup 0 3 7 9)
theorem t89673_ok : checkTreeNode 12 85 11 [1,4,7,0,9,8,6,10,2,0,3] [] [] t89673 = true := by
  decide +kernel
def t89672 : CertTree := (.conflictDup 2 4 4 6)
theorem t89672_ok : checkTreeNode 12 85 11 [1,4,7,10,9,8,6,0,2,0,3] [] [] t89672 = true := by
  decide +kernel
def t89671 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89671_ok : checkTreeNode 12 85 11 [1,4,7,0,9,8,6,0,2,0,3] [10] [] t89671 = true := by
  decide +kernel
def t89670 : CertTree := (.conflictDup 5 7 8 11)
theorem t89670_ok : checkTreeNode 12 85 11 [1,4,7,0,8,9,6,0,2,10,3] [] [] t89670 = true := by
  decide +kernel
def t89669 : CertTree := (.conflictDup 0 3 7 9)
theorem t89669_ok : checkTreeNode 12 85 11 [1,4,7,0,8,9,6,10,2,0,3] [] [] t89669 = true := by
  decide +kernel
def t89668 : CertTree := (.conflictDup 2 4 4 6)
theorem t89668_ok : checkTreeNode 12 85 11 [1,4,7,10,8,9,6,0,2,0,3] [] [] t89668 = true := by
  decide +kernel
def t89667 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89667_ok : checkTreeNode 12 85 11 [1,4,7,0,8,9,6,0,2,0,3] [10] [] t89667 = true := by
  decide +kernel
def t53867 : CertTree := (.advance 9 11 t89716)
theorem t53867_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,6,0,2,7,3] [] [] t53867 = true := by
  dsimp only [t53867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89716_ok]
  decide +kernel
def t53866 : CertTree := (.advance 9 11 t89715)
theorem t53866_ok : checkTreeNode 12 85 10 [1,4,0,8,0,0,6,0,2,7,3] [] [] t53866 = true := by
  dsimp only [t53866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89715_ok]
  decide +kernel
def t53865 : CertTree := (.branch false t89711 [(2,t89712),(3,t89713),(7,t89714)])
theorem t53865_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,6,0,2,9,3] [] [] t53865 = true := by
  dsimp only [t53865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89711_ok,t89712_ok,t89713_ok,t89714_ok]
  decide +kernel
def t53864 : CertTree := (.conflictDup 4 6 6 8)
theorem t53864_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,6,9,2,0,3] [] [] t53864 = true := by
  decide +kernel
def t53863 : CertTree := (.branch false t89707 [(2,t89708),(7,t89709),(9,t89710)])
theorem t53863_ok : checkTreeNode 12 85 10 [1,4,0,9,8,7,6,0,2,0,3] [] [] t53863 = true := by
  dsimp only [t53863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89707_ok,t89708_ok,t89709_ok,t89710_ok]
  decide +kernel
def t53862 : CertTree := (.conflictDup 1 3 5 7)
theorem t53862_ok : checkTreeNode 12 85 10 [1,4,9,0,8,7,6,0,2,0,3] [] [] t53862 = true := by
  decide +kernel
def t53861 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53861_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,6,0,2,0,3] [9] [] t53861 = true := by
  decide +kernel
def t53860 : CertTree := (.branch false t89703 [(2,t89704),(4,t89705),(7,t89706)])
theorem t53860_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,6,0,2,9,3] [] [] t53860 = true := by
  dsimp only [t53860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89703_ok,t89704_ok,t89705_ok,t89706_ok]
  decide +kernel
def t53859 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53859_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,6,9,2,0,3] [] [] t53859 = true := by
  decide +kernel
def t53858 : CertTree := (.branch false t89699 [(2,t89700),(7,t89701),(9,t89702)])
theorem t53858_ok : checkTreeNode 12 85 10 [1,4,0,8,9,7,6,0,2,0,3] [] [] t53858 = true := by
  dsimp only [t53858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89699_ok,t89700_ok,t89701_ok,t89702_ok]
  decide +kernel
def t53857 : CertTree := (.conflictDup 1 3 5 7)
theorem t53857_ok : checkTreeNode 12 85 10 [1,4,9,8,0,7,6,0,2,0,3] [] [] t53857 = true := by
  decide +kernel
def t53856 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53856_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,6,0,2,0,3] [9] [] t53856 = true := by
  decide +kernel
def t53855 : CertTree := (.conflictDup 7 9 9 11)
theorem t53855_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,9,2,8,3] [] [] t53855 = true := by
  decide +kernel
def t53854 : CertTree := (.advance 8 10 t89698)
theorem t53854_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,6,0,2,8,3] [] [] t53854 = true := by
  dsimp only [t53854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89698_ok]
  decide +kernel
def t53853 : CertTree := (.advance 8 10 t89697)
theorem t53853_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,6,0,2,8,3] [] [] t53853 = true := by
  dsimp only [t53853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89697_ok]
  decide +kernel
def t53852 : CertTree := (.conflictDup 1 3 8 11)
theorem t53852_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,6,0,2,8,3] [] [] t53852 = true := by
  decide +kernel
def t53851 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53851_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,6,0,2,8,3] [9] [] t53851 = true := by
  decide +kernel
def t53850 : CertTree := (.conflictDup 5 7 8 11)
theorem t53850_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,6,0,2,9,3] [] [] t53850 = true := by
  decide +kernel
def t53849 : CertTree := (.conflictDup 4 6 6 8)
theorem t53849_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,6,9,2,0,3] [] [] t53849 = true := by
  decide +kernel
def t53848 : CertTree := (.branch false t89693 [(2,t89694),(7,t89695),(9,t89696)])
theorem t53848_ok : checkTreeNode 12 85 10 [1,4,0,9,7,8,6,0,2,0,3] [] [] t53848 = true := by
  dsimp only [t53848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89693_ok,t89694_ok,t89695_ok,t89696_ok]
  decide +kernel
def t53847 : CertTree := (.conflictDup 0 3 5 7)
theorem t53847_ok : checkTreeNode 12 85 10 [1,4,9,0,7,8,6,0,2,0,3] [] [] t53847 = true := by
  decide +kernel
def t53846 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53846_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,6,0,2,0,3] [9] [] t53846 = true := by
  decide +kernel
def t53845 : CertTree := (.branch false t89689 [(2,t89690),(5,t89691),(7,t89692)])
theorem t53845_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,6,0,2,9,3] [] [] t53845 = true := by
  dsimp only [t53845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89689_ok,t89690_ok,t89691_ok,t89692_ok]
  decide +kernel
def t53844 : CertTree := (.conflictDup 3 5 6 8)
theorem t53844_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,6,9,2,0,3] [] [] t53844 = true := by
  decide +kernel
def t53843 : CertTree := (.conflictDup 3 5 5 7)
theorem t53843_ok : checkTreeNode 12 85 10 [1,4,0,8,7,9,6,0,2,0,3] [] [] t53843 = true := by
  decide +kernel
def t53842 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t53842_ok : checkTreeNode 12 85 10 [1,4,9,8,7,0,6,0,2,0,3] [] [] t53842 = true := by
  decide +kernel
def t53841 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53841_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,6,0,2,0,3] [9] [] t53841 = true := by
  decide +kernel
def t53840 : CertTree := (.conflictDup 1 3 9 11)
theorem t53840_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,6,0,2,9,3] [] [] t53840 = true := by
  decide +kernel
def t53839 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t53839_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,6,9,2,0,3] [] [] t53839 = true := by
  decide +kernel
def t53838 : CertTree := (.branch false t89685 [(3,t89686),(7,t89687),(9,t89688)])
theorem t53838_ok : checkTreeNode 12 85 10 [1,4,8,0,7,9,6,0,2,0,3] [] [] t53838 = true := by
  dsimp only [t53838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89685_ok,t89686_ok,t89687_ok,t89688_ok]
  decide +kernel
def t53837 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t53837_ok : checkTreeNode 12 85 10 [1,4,8,9,7,0,6,0,2,0,3] [] [] t53837 = true := by
  decide +kernel
def t53836 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53836_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,6,0,2,0,3] [9] [] t53836 = true := by
  decide +kernel
def t53835 : CertTree := (.conflictDup 7 9 9 11)
theorem t53835_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,9,2,8,3] [] [] t53835 = true := by
  decide +kernel
def t53834 : CertTree := (.advance 8 10 t89684)
theorem t53834_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,6,0,2,8,3] [] [] t53834 = true := by
  dsimp only [t53834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89684_ok]
  decide +kernel
def t53833 : CertTree := (.advance 8 10 t89683)
theorem t53833_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,6,0,2,8,3] [] [] t53833 = true := by
  dsimp only [t53833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89683_ok]
  decide +kernel
def t53832 : CertTree := (.conflictDup 1 3 8 11)
theorem t53832_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,6,0,2,8,3] [] [] t53832 = true := by
  decide +kernel
def t53831 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53831_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,6,0,2,8,3] [9] [] t53831 = true := by
  decide +kernel
def t53830 : CertTree := (.conflictDup 5 7 8 11)
theorem t53830_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,6,0,2,9,3] [] [] t53830 = true := by
  decide +kernel
def t53829 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53829_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,6,9,2,0,3] [] [] t53829 = true := by
  decide +kernel
def t53828 : CertTree := (.branch false t89679 [(2,t89680),(7,t89681),(9,t89682)])
theorem t53828_ok : checkTreeNode 12 85 10 [1,4,0,7,9,8,6,0,2,0,3] [] [] t53828 = true := by
  dsimp only [t53828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89679_ok,t89680_ok,t89681_ok,t89682_ok]
  decide +kernel
def t53827 : CertTree := (.conflictDup 0 3 5 7)
theorem t53827_ok : checkTreeNode 12 85 10 [1,4,9,7,0,8,6,0,2,0,3] [] [] t53827 = true := by
  decide +kernel
def t53826 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53826_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,6,0,2,0,3] [9] [] t53826 = true := by
  decide +kernel
def t53825 : CertTree := (.branch false t89675 [(2,t89676),(5,t89677),(7,t89678)])
theorem t53825_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,6,0,2,9,3] [] [] t53825 = true := by
  dsimp only [t53825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89675_ok,t89676_ok,t89677_ok,t89678_ok]
  decide +kernel
def t53824 : CertTree := (.conflictDup 3 5 6 8)
theorem t53824_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,6,9,2,0,3] [] [] t53824 = true := by
  decide +kernel
def t53823 : CertTree := (.conflictDup 3 5 5 7)
theorem t53823_ok : checkTreeNode 12 85 10 [1,4,0,7,8,9,6,0,2,0,3] [] [] t53823 = true := by
  decide +kernel
def t53822 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t53822_ok : checkTreeNode 12 85 10 [1,4,9,7,8,0,6,0,2,0,3] [] [] t53822 = true := by
  decide +kernel
def t53821 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53821_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,6,0,2,0,3] [9] [] t53821 = true := by
  decide +kernel
def t53820 : CertTree := (.conflictDup 0 3 9 11)
theorem t53820_ok : checkTreeNode 12 85 10 [1,4,7,0,0,8,6,0,2,9,3] [] [] t53820 = true := by
  decide +kernel
def t53819 : CertTree := (.conflictDup 1 3 7 9)
theorem t53819_ok : checkTreeNode 12 85 10 [1,4,7,0,0,8,6,9,2,0,3] [] [] t53819 = true := by
  decide +kernel
def t53818 : CertTree := (.branch false t89671 [(3,t89672),(7,t89673),(9,t89674)])
theorem t53818_ok : checkTreeNode 12 85 10 [1,4,7,0,9,8,6,0,2,0,3] [] [] t53818 = true := by
  dsimp only [t53818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89671_ok,t89672_ok,t89673_ok,t89674_ok]
  decide +kernel
def t53817 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53817_ok : checkTreeNode 12 85 10 [1,4,7,9,0,8,6,0,2,0,3] [] [] t53817 = true := by
  decide +kernel
def t53816 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t53816_ok : checkTreeNode 12 85 10 [1,4,7,0,0,8,6,0,2,0,3] [9] [] t53816 = true := by
  decide +kernel
def t53815 : CertTree := (.conflictDup 0 3 9 11)
theorem t53815_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,6,0,2,9,3] [] [] t53815 = true := by
  decide +kernel
def t53814 : CertTree := (.conflictDup 1 3 7 9)
theorem t53814_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,6,9,2,0,3] [] [] t53814 = true := by
  decide +kernel
def t53813 : CertTree := (.branch false t89667 [(3,t89668),(7,t89669),(9,t89670)])
theorem t53813_ok : checkTreeNode 12 85 10 [1,4,7,0,8,9,6,0,2,0,3] [] [] t53813 = true := by
  dsimp only [t53813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89667_ok,t89668_ok,t89669_ok,t89670_ok]
  decide +kernel
def t53812 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t53812_ok : checkTreeNode 12 85 10 [1,4,7,9,8,0,6,0,2,0,3] [] [] t53812 = true := by
  decide +kernel
def t53811 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53811_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,6,0,2,0,3] [9] [] t53811 = true := by
  decide +kernel
def t28672 : CertTree := (.conflictDup 7 9 9 11)
theorem t28672_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,6,8,2,7,3] [] [] t28672 = true := by
  decide +kernel
def t28671 : CertTree := (.dual 4 [(1,p 0x4a102c91c318818c2),(1,p 0x842059218c6),(1,p 0x2108162108),(1,p 0x162108)] [])
theorem t28671_ok : checkTreeNode 12 85 9 [1,4,0,0,0,8,6,0,2,7,3] [] [] t28671 = true := by
  decide +kernel
def t28670 : CertTree := (.advance 8 10 t53867)
theorem t28670_ok : checkTreeNode 12 85 9 [1,4,0,0,8,0,6,0,2,7,3] [] [] t28670 = true := by
  dsimp only [t28670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53867_ok]
  decide +kernel
def t28669 : CertTree := (.advance 8 10 t53866)
theorem t28669_ok : checkTreeNode 12 85 9 [1,4,0,8,0,0,6,0,2,7,3] [] [] t28669 = true := by
  dsimp only [t28669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53866_ok]
  decide +kernel
def t28668 : CertTree := (.conflictDup 1 3 8 11)
theorem t28668_ok : checkTreeNode 12 85 9 [1,4,8,0,0,0,6,0,2,7,3] [] [] t28668 = true := by
  decide +kernel
def t28667 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t28667_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,6,0,2,7,3] [8] [] t28667 = true := by
  decide +kernel
def t28666 : CertTree := (.conflictDup 5 7 8 11)
theorem t28666_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,0,2,8,3] [] [] t28666 = true := by
  decide +kernel
def t28665 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28665_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,8,2,0,3] [] [] t28665 = true := by
  decide +kernel
def t28664 : CertTree := (.branch false t53861 [(2,t53862),(3,t53863),(7,t53864),(9,t53865)])
theorem t28664_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,6,0,2,0,3] [] [] t28664 = true := by
  dsimp only [t28664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53861_ok,t53862_ok,t53863_ok,t53864_ok,t53865_ok]
  decide +kernel
def t28663 : CertTree := (.branch false t53856 [(2,t53857),(4,t53858),(7,t53859),(9,t53860)])
theorem t28663_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,6,0,2,0,3] [] [] t28663 = true := by
  dsimp only [t28663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53856_ok,t53857_ok,t53858_ok,t53859_ok,t53860_ok]
  decide +kernel
def t28662 : CertTree := (.conflictDup 0 3 5 7)
theorem t28662_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,6,0,2,0,3] [] [] t28662 = true := by
  decide +kernel
def t28661 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28661_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,6,0,2,0,3] [8] [] t28661 = true := by
  decide +kernel
def t28660 : CertTree := (.branch false t53851 [(2,t53852),(3,t53853),(5,t53854),(7,t53855)])
theorem t28660_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,0,2,8,3] [] [] t28660 = true := by
  dsimp only [t28660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53851_ok,t53852_ok,t53853_ok,t53854_ok,t53855_ok]
  decide +kernel
def t28659 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28659_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,8,2,0,3] [] [] t28659 = true := by
  decide +kernel
def t28658 : CertTree := (.branch false t53846 [(2,t53847),(3,t53848),(7,t53849),(9,t53850)])
theorem t28658_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,6,0,2,0,3] [] [] t28658 = true := by
  dsimp only [t28658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53846_ok,t53847_ok,t53848_ok,t53849_ok,t53850_ok]
  decide +kernel
def t28657 : CertTree := (.branch false t53841 [(2,t53842),(5,t53843),(7,t53844),(9,t53845)])
theorem t28657_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,6,0,2,0,3] [] [] t28657 = true := by
  dsimp only [t28657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53841_ok,t53842_ok,t53843_ok,t53844_ok,t53845_ok]
  decide +kernel
def t28656 : CertTree := (.branch false t53836 [(3,t53837),(5,t53838),(7,t53839),(9,t53840)])
theorem t28656_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,6,0,2,0,3] [] [] t28656 = true := by
  dsimp only [t28656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53836_ok,t53837_ok,t53838_ok,t53839_ok,t53840_ok]
  decide +kernel
def t28655 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28655_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,6,0,2,0,3] [8] [] t28655 = true := by
  decide +kernel
def t28654 : CertTree := (.branch false t53831 [(2,t53832),(4,t53833),(5,t53834),(7,t53835)])
theorem t28654_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,0,2,8,3] [] [] t28654 = true := by
  dsimp only [t28654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53831_ok,t53832_ok,t53833_ok,t53834_ok,t53835_ok]
  decide +kernel
def t28653 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28653_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,8,2,0,3] [] [] t28653 = true := by
  decide +kernel
def t28652 : CertTree := (.branch false t53826 [(2,t53827),(4,t53828),(7,t53829),(9,t53830)])
theorem t28652_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,6,0,2,0,3] [] [] t28652 = true := by
  dsimp only [t28652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53826_ok,t53827_ok,t53828_ok,t53829_ok,t53830_ok]
  decide +kernel
def t28651 : CertTree := (.branch false t53821 [(2,t53822),(5,t53823),(7,t53824),(9,t53825)])
theorem t28651_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,6,0,2,0,3] [] [] t28651 = true := by
  dsimp only [t28651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53821_ok,t53822_ok,t53823_ok,t53824_ok,t53825_ok]
  decide +kernel
def t28650 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28650_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,6,0,2,0,3] [] [] t28650 = true := by
  decide +kernel
def t28649 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28649_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,6,0,2,0,3] [8] [] t28649 = true := by
  decide +kernel
def t28648 : CertTree := (.conflictDup 1 3 9 11)
theorem t28648_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,0,2,8,3] [] [] t28648 = true := by
  decide +kernel
def t28647 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a278c41852082902),(1,p 0xb96a48b52089e68a41842082102),(2,p 0xb96a48b52089e68841842082102),(3,p 0x5cb52479a2908),(1,p 0xb5286962108)] [])
theorem t28647_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,8,2,0,3] [] [] t28647 = true := by
  decide +kernel
def t28646 : CertTree := (.branch false t53816 [(3,t53817),(4,t53818),(7,t53819),(9,t53820)])
theorem t28646_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,6,0,2,0,3] [] [] t28646 = true := by
  dsimp only [t28646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53816_ok,t53817_ok,t53818_ok,t53819_ok,t53820_ok]
  decide +kernel
def t28645 : CertTree := (.branch false t53811 [(3,t53812),(5,t53813),(7,t53814),(9,t53815)])
theorem t28645_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,6,0,2,0,3] [] [] t28645 = true := by
  dsimp only [t28645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53811_ok,t53812_ok,t53813_ok,t53814_ok,t53815_ok]
  decide +kernel
def t28644 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28644_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,6,0,2,0,3] [] [] t28644 = true := by
  decide +kernel
def t28643 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t28643_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,6,0,2,0,3] [8] [] t28643 = true := by
  decide +kernel
def t14425 : CertTree := (.branch false t28667 [(2,t28668),(3,t28669),(4,t28670),(5,t28671),(7,t28672)])
theorem t14425_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,0,2,7,3] [] [] t14425 = true := by
  dsimp only [t14425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28667_ok,t28668_ok,t28669_ok,t28670_ok,t28671_ok,t28672_ok]
  decide +kernel
def t14424 : CertTree := (.dual 10002 [(194,p 0x2e5a922d4816a39544f34518828c2),(387,p 0x2e5a922d4816a39344f34518828c2),(193,p 0x2e5a922d4816a39344f2c418820c2),(32,p 0x2e5a922d4816a39134b2c418820c2),(194,p 0x2e5a922d4816a39134b24418820c2),(452,p 0xb96a48f34b1c318818c2)] [])
theorem t14424_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,7,2,0,3] [] [] t14424 = true := by
  decide +kernel
def t14423 : CertTree := (.branch false t28661 [(2,t28662),(3,t28663),(4,t28664),(7,t28665),(9,t28666)])
theorem t14423_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,6,0,2,0,3] [] [] t14423 = true := by
  dsimp only [t14423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28661_ok,t28662_ok,t28663_ok,t28664_ok,t28665_ok,t28666_ok]
  decide +kernel
def t14422 : CertTree := (.branch false t28655 [(2,t28656),(3,t28657),(5,t28658),(7,t28659),(9,t28660)])
theorem t14422_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,6,0,2,0,3] [] [] t14422 = true := by
  dsimp only [t14422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28655_ok,t28656_ok,t28657_ok,t28658_ok,t28659_ok,t28660_ok]
  decide +kernel
def t14421 : CertTree := (.branch false t28649 [(2,t28650),(4,t28651),(5,t28652),(7,t28653),(9,t28654)])
theorem t14421_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,6,0,2,0,3] [] [] t14421 = true := by
  dsimp only [t14421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28649_ok,t28650_ok,t28651_ok,t28652_ok,t28653_ok,t28654_ok]
  decide +kernel
def t14420 : CertTree := (.branch false t28643 [(3,t28644),(4,t28645),(5,t28646),(7,t28647),(9,t28648)])
theorem t14420_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,6,0,2,0,3] [] [] t14420 = true := by
  dsimp only [t14420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28643_ok,t28644_ok,t28645_ok,t28646_ok,t28647_ok,t28648_ok]
  decide +kernel
def t14419 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t14419_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,6,0,2,0,3] [7] [] t14419 = true := by
  decide +kernel
def t6839 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t6839_ok : checkTreeNode 12 85 7 [1,3,0,5,6,0,0,0,0,2,0] [] [] t6839 = true := by
  decide +kernel
def t6838 : CertTree := (.dual 48 [(2,p 0xb96b5175d74d11ca40c51852882942),(1,p 0x2e5ad45d74d13c62902946),(2,p 0x172d6a2eba289e3148),(3,p 0x172d6a2e8a279a2948),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t6838_ok : checkTreeNode 12 85 7 [1,3,6,5,0,0,0,0,0,2,0] [] [] t6838 = true := by
  decide +kernel
def t6837 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t6837_ok : checkTreeNode 12 85 7 [1,3,0,5,0,0,0,0,0,2,0] [6] [] t6837 = true := by
  decide +kernel
def t6691 : CertTree := (.dual 4 [(1,p 0x133cd2c91c318818c2),(1,p 0x2279a59218c6),(1,p 0x89e6962108),(1,p 0x1e6962108)] [])
theorem t6691_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,0,2,6,3] [] [] t6691 = true := by
  decide +kernel
def t6690 : CertTree := (.dual 10002 [(1111,p 0x5cb5245a904d33cd2c418820c2),(556,p 0x5cb5245a904cf34d24318818c2)] [])
theorem t6690_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,6,2,0,3] [] [] t6690 = true := by
  decide +kernel
def t6689 : CertTree := (.branch false t14419 [(2,t14420),(3,t14421),(4,t14422),(5,t14423),(7,t14424),(9,t14425)])
theorem t6689_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,6,0,2,0,3] [] [] t6689 = true := by
  dsimp only [t6689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14419_ok,t14420_ok,t14421_ok,t14422_ok,t14423_ok,t14424_ok,t14425_ok]
  decide +kernel
end Pure12L85
