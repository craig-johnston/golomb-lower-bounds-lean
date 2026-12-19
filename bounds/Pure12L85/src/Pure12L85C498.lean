import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188413 : CertTree := (.conflictDup 4 7 8 11)
theorem t188413_ok : checkTreeNode 12 85 14 [1,3,11,0,6,2,13,10,9,7,5] [] [] t188413 = true := by
  decide +kernel
def t188412 : CertTree := (.conflictDup 3 6 8 11)
theorem t188412_ok : checkTreeNode 12 85 14 [1,3,11,13,6,2,0,10,9,7,5] [] [] t188412 = true := by
  decide +kernel
def t188411 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188411_ok : checkTreeNode 12 85 14 [1,3,11,0,6,2,0,10,9,7,5] [13] [] t188411 = true := by
  decide +kernel
def t188410 : CertTree := (.conflictDup 6 8 8 11)
theorem t188410_ok : checkTreeNode 12 85 14 [1,3,11,0,6,2,13,9,10,7,5] [] [] t188410 = true := by
  decide +kernel
def t188409 : CertTree := (.conflictDup 3 5 7 9)
theorem t188409_ok : checkTreeNode 12 85 14 [1,3,11,13,6,2,0,9,10,7,5] [] [] t188409 = true := by
  decide +kernel
def t188408 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188408_ok : checkTreeNode 12 85 14 [1,3,11,0,6,2,0,9,10,7,5] [13] [] t188408 = true := by
  decide +kernel
def t161356 : CertTree := (.branch false t188411 [(3,t188412),(6,t188413)])
theorem t161356_ok : checkTreeNode 12 85 13 [1,3,11,0,6,2,0,10,9,7,5] [] [] t161356 = true := by
  dsimp only [t161356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188411_ok,t188412_ok,t188413_ok]
  decide +kernel
def t161355 : CertTree := (.branch false t188408 [(3,t188409),(6,t188410)])
theorem t161355_ok : checkTreeNode 12 85 13 [1,3,11,0,6,2,0,9,10,7,5] [] [] t161355 = true := by
  dsimp only [t161355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188408_ok,t188409_ok,t188410_ok]
  decide +kernel
def t123126 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t123126_ok : checkTreeNode 12 85 12 [1,3,0,10,0,2,6,11,9,7,5] [] [] t123126 = true := by
  decide +kernel
def t123125 : CertTree := (.conflictDup 3 5 8 11)
theorem t123125_ok : checkTreeNode 12 85 12 [1,3,0,10,11,2,6,0,9,7,5] [] [] t123125 = true := by
  decide +kernel
def t123124 : CertTree := (.conflictDup 2 4 8 11)
theorem t123124_ok : checkTreeNode 12 85 12 [1,3,11,10,0,2,6,0,9,7,5] [] [] t123124 = true := by
  decide +kernel
def t123123 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123123_ok : checkTreeNode 12 85 12 [1,3,0,10,0,2,6,0,9,7,5] [11] [] t123123 = true := by
  decide +kernel
def t123122 : CertTree := (.conflictDup 6 8 8 10)
theorem t123122_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,6,11,10,7,5] [] [] t123122 = true := by
  decide +kernel
def t123121 : CertTree := (.conflictDup 3 6 8 11)
theorem t123121_ok : checkTreeNode 12 85 12 [1,3,0,9,11,2,6,0,10,7,5] [] [] t123121 = true := by
  decide +kernel
def t123120 : CertTree := (.dual 20 [(1,p 0x2e4a0e25061e3148),(3,p 0x26420e21061e3148)] [])
theorem t123120_ok : checkTreeNode 12 85 12 [1,3,11,9,0,2,6,0,10,7,5] [] [] t123120 = true := by
  decide +kernel
def t123119 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123119_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,6,0,10,7,5] [11] [] t123119 = true := by
  decide +kernel
def t123118 : CertTree := (.conflictDup 5 8 8 10)
theorem t123118_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,6,10,11,7,5] [] [] t123118 = true := by
  decide +kernel
def t123117 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a34618830c2),(1429,p 0x94a418c6)] [])
theorem t123117_ok : checkTreeNode 12 85 12 [1,3,0,9,11,2,6,10,0,7,5] [] [] t123117 = true := by
  decide +kernel
def t123116 : CertTree := (.dual 5 [(1,p 0x1729281e3148)] [])
theorem t123116_ok : checkTreeNode 12 85 12 [1,3,11,9,0,2,6,10,0,7,5] [] [] t123116 = true := by
  decide +kernel
def t123115 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123115_ok : checkTreeNode 12 85 12 [1,3,0,9,0,2,6,10,0,7,5] [11] [] t123115 = true := by
  decide +kernel
def t123114 : CertTree := (.conflictDup 6 8 8 11)
theorem t123114_ok : checkTreeNode 12 85 12 [1,3,0,0,6,2,11,10,9,7,5] [] [] t123114 = true := by
  decide +kernel
def t123113 : CertTree := (.conflictDup 3 6 7 9)
theorem t123113_ok : checkTreeNode 12 85 12 [1,3,0,11,6,2,0,10,9,7,5] [] [] t123113 = true := by
  decide +kernel
def t123112 : CertTree := (.advance 9 11 t161356)
theorem t123112_ok : checkTreeNode 12 85 12 [1,3,11,0,6,2,0,10,9,7,5] [] [] t123112 = true := by
  dsimp only [t123112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161356_ok]
  decide +kernel
def t123111 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123111_ok : checkTreeNode 12 85 12 [1,3,0,0,6,2,0,10,9,7,5] [11] [] t123111 = true := by
  decide +kernel
def t123110 : CertTree := (.conflictDup 5 8 8 11)
theorem t123110_ok : checkTreeNode 12 85 12 [1,3,0,0,6,2,11,9,10,7,5] [] [] t123110 = true := by
  decide +kernel
def t123109 : CertTree := (.conflictDup 3 5 8 10)
theorem t123109_ok : checkTreeNode 12 85 12 [1,3,0,11,6,2,0,9,10,7,5] [] [] t123109 = true := by
  decide +kernel
def t123108 : CertTree := (.advance 9 11 t161355)
theorem t123108_ok : checkTreeNode 12 85 12 [1,3,11,0,6,2,0,9,10,7,5] [] [] t123108 = true := by
  dsimp only [t123108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161355_ok]
  decide +kernel
def t123107 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123107_ok : checkTreeNode 12 85 12 [1,3,0,0,6,2,0,9,10,7,5] [11] [] t123107 = true := by
  decide +kernel
def t123106 : CertTree := (.conflictDup 5 8 8 11)
theorem t123106_ok : checkTreeNode 12 85 12 [1,3,0,6,0,2,8,11,9,7,5] [] [] t123106 = true := by
  decide +kernel
def t123105 : CertTree := (.conflictDup 4 7 8 11)
theorem t123105_ok : checkTreeNode 12 85 12 [1,3,0,6,11,2,8,0,9,7,5] [] [] t123105 = true := by
  decide +kernel
def t123104 : CertTree := (.conflictDup 0 4 8 11)
theorem t123104_ok : checkTreeNode 12 85 12 [1,3,11,6,0,2,8,0,9,7,5] [] [] t123104 = true := by
  decide +kernel
def t123103 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123103_ok : checkTreeNode 12 85 12 [1,3,0,6,0,2,8,0,9,7,5] [11] [] t123103 = true := by
  decide +kernel
def t86102 : CertTree := (.conflictDup 6 8 8 10)
theorem t86102_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,6,10,9,7,5] [] [] t86102 = true := by
  decide +kernel
def t86101 : CertTree := (.conflictDup 4 6 9 11)
theorem t86101_ok : checkTreeNode 12 85 11 [1,3,0,0,10,2,6,0,9,7,5] [] [] t86101 = true := by
  decide +kernel
def t86100 : CertTree := (.branch false t123123 [(2,t123124),(4,t123125),(7,t123126)])
theorem t86100_ok : checkTreeNode 12 85 11 [1,3,0,10,0,2,6,0,9,7,5] [] [] t86100 = true := by
  dsimp only [t86100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123123_ok,t123124_ok,t123125_ok,t123126_ok]
  decide +kernel
def t86099 : CertTree := (.dual 2 [(1,p 0x21081a2108),(1,p 0x84202108)] [])
theorem t86099_ok : checkTreeNode 12 85 11 [1,3,10,0,0,2,6,0,9,7,5] [] [] t86099 = true := by
  decide +kernel
def t86098 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86098_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,6,0,9,7,5] [10] [] t86098 = true := by
  decide +kernel
def t86097 : CertTree := (.branch false t123119 [(2,t123120),(4,t123121),(7,t123122)])
theorem t86097_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,6,0,10,7,5] [] [] t86097 = true := by
  dsimp only [t86097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123119_ok,t123120_ok,t123121_ok,t123122_ok]
  decide +kernel
def t86096 : CertTree := (.branch false t123115 [(2,t123116),(4,t123117),(8,t123118)])
theorem t86096_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,6,10,0,7,5] [] [] t86096 = true := by
  dsimp only [t86096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123115_ok,t123116_ok,t123117_ok,t123118_ok]
  decide +kernel
def t86095 : CertTree := (.conflictDup 4 6 9 11)
theorem t86095_ok : checkTreeNode 12 85 11 [1,3,0,9,10,2,6,0,0,7,5] [] [] t86095 = true := by
  decide +kernel
def t86094 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t86094_ok : checkTreeNode 12 85 11 [1,3,10,9,0,2,6,0,0,7,5] [] [] t86094 = true := by
  decide +kernel
def t86093 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86093_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,6,0,0,7,5] [10] [] t86093 = true := by
  decide +kernel
def t86092 : CertTree := (.conflictDup 6 8 8 10)
theorem t86092_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,6,10,7,9,5] [] [] t86092 = true := by
  decide +kernel
def t86091 : CertTree := (.dual 4 [(1,p 0x13210710830d24318818c2)] [])
theorem t86091_ok : checkTreeNode 12 85 11 [1,3,0,0,10,2,6,0,7,9,5] [] [] t86091 = true := by
  decide +kernel
def t86090 : CertTree := (.dual 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] [])
theorem t86090_ok : checkTreeNode 12 85 11 [1,3,0,10,0,2,6,0,7,9,5] [] [] t86090 = true := by
  decide +kernel
def t86089 : CertTree := (.conflictDup 0 3 9 11)
theorem t86089_ok : checkTreeNode 12 85 11 [1,3,10,0,0,2,6,0,7,9,5] [] [] t86089 = true := by
  decide +kernel
def t86088 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86088_ok : checkTreeNode 12 85 11 [1,3,0,0,0,2,6,0,7,9,5] [10] [] t86088 = true := by
  decide +kernel
def t86087 : CertTree := (.branch false t123111 [(2,t123112),(3,t123113),(6,t123114)])
theorem t86087_ok : checkTreeNode 12 85 11 [1,3,0,0,6,2,0,10,9,7,5] [] [] t86087 = true := by
  dsimp only [t86087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123111_ok,t123112_ok,t123113_ok,t123114_ok]
  decide +kernel
def t86086 : CertTree := (.conflictDup 5 7 9 11)
theorem t86086_ok : checkTreeNode 12 85 11 [1,3,0,0,6,2,10,0,9,7,5] [] [] t86086 = true := by
  decide +kernel
def t86085 : CertTree := (.conflictDup 3 5 8 10)
theorem t86085_ok : checkTreeNode 12 85 11 [1,3,0,10,6,2,0,0,9,7,5] [] [] t86085 = true := by
  decide +kernel
def t86084 : CertTree := (.dual 2 [(1,p 0x113c73982108),(1,p 0x84202108)] [])
theorem t86084_ok : checkTreeNode 12 85 11 [1,3,10,0,6,2,0,0,9,7,5] [] [] t86084 = true := by
  decide +kernel
def t86083 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t86083_ok : checkTreeNode 12 85 11 [1,3,0,0,6,2,0,0,9,7,5] [10] [] t86083 = true := by
  decide +kernel
def t86082 : CertTree := (.branch false t123107 [(2,t123108),(3,t123109),(6,t123110)])
theorem t86082_ok : checkTreeNode 12 85 11 [1,3,0,0,6,2,0,9,10,7,5] [] [] t86082 = true := by
  dsimp only [t86082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123107_ok,t123108_ok,t123109_ok,t123110_ok]
  decide +kernel
def t86081 : CertTree := (.conflictDup 5 7 9 11)
theorem t86081_ok : checkTreeNode 12 85 11 [1,3,0,0,6,2,10,9,0,7,5] [] [] t86081 = true := by
  decide +kernel
def t86080 : CertTree := (.dual 9997 [(588,p 0x5cb4a0b92730939441c834618830c2),(294,p 0x5cb4a0990730839439c834518828c2),(1471,p 0x4a52)] [])
theorem t86080_ok : checkTreeNode 12 85 11 [1,3,0,10,6,2,0,9,0,7,5] [] [] t86080 = true := by
  decide +kernel
def t86079 : CertTree := (.dual 9998 [(588,p 0x5cb4a0992730839478c41862083102),(2353,p 0x52523c73982108)] [])
theorem t86079_ok : checkTreeNode 12 85 11 [1,3,10,0,6,2,0,9,0,7,5] [] [] t86079 = true := by
  decide +kernel
def t86078 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86078_ok : checkTreeNode 12 85 11 [1,3,0,0,6,2,0,9,0,7,5] [10] [] t86078 = true := by
  decide +kernel
def t86077 : CertTree := (.conflictDup 5 7 9 11)
theorem t86077_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,10,9,8,7,5] [] [] t86077 = true := by
  decide +kernel
def t86076 : CertTree := (.conflictDup 4 6 9 11)
theorem t86076_ok : checkTreeNode 12 85 11 [1,3,0,6,10,2,0,9,8,7,5] [] [] t86076 = true := by
  decide +kernel
def t86075 : CertTree := (.conflictDup 0 4 8 11)
theorem t86075_ok : checkTreeNode 12 85 11 [1,3,10,6,0,2,0,9,8,7,5] [] [] t86075 = true := by
  decide +kernel
def t86074 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86074_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,0,9,8,7,5] [10] [] t86074 = true := by
  decide +kernel
def t86073 : CertTree := (.dual 10003 [(323,p 0x2641483c618830c2),(967,p 0x1e314824418820c2)] [])
theorem t86073_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,9,10,8,7,5] [] [] t86073 = true := by
  decide +kernel
def t86072 : CertTree := (.conflictDup 4 6 9 11)
theorem t86072_ok : checkTreeNode 12 85 11 [1,3,0,6,10,2,9,0,8,7,5] [] [] t86072 = true := by
  decide +kernel
def t86071 : CertTree := (.conflictDup 0 4 8 11)
theorem t86071_ok : checkTreeNode 12 85 11 [1,3,10,6,0,2,9,0,8,7,5] [] [] t86071 = true := by
  decide +kernel
def t86070 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86070_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,9,0,8,7,5] [10] [] t86070 = true := by
  decide +kernel
def t86069 : CertTree := (.conflictDup 5 7 9 11)
theorem t86069_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,10,8,9,7,5] [] [] t86069 = true := by
  decide +kernel
def t86068 : CertTree := (.conflictDup 4 6 9 11)
theorem t86068_ok : checkTreeNode 12 85 11 [1,3,0,6,10,2,0,8,9,7,5] [] [] t86068 = true := by
  decide +kernel
def t86067 : CertTree := (.conflictDup 2 4 8 10)
theorem t86067_ok : checkTreeNode 12 85 11 [1,3,10,6,0,2,0,8,9,7,5] [] [] t86067 = true := by
  decide +kernel
def t86066 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86066_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,0,8,9,7,5] [10] [] t86066 = true := by
  decide +kernel
def t86065 : CertTree := (.branch false t123103 [(2,t123104),(4,t123105),(7,t123106)])
theorem t86065_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,8,0,9,7,5] [] [] t86065 = true := by
  dsimp only [t86065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123103_ok,t123104_ok,t123105_ok,t123106_ok]
  decide +kernel
def t86064 : CertTree := (.dual 10003 [(323,p 0x2641483c618830c2),(967,p 0x1e314824418820c2)] [])
theorem t86064_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,10,9,7,8,5] [] [] t86064 = true := by
  decide +kernel
def t86063 : CertTree := (.conflictDup 3 5 7 9)
theorem t86063_ok : checkTreeNode 12 85 11 [1,3,0,6,10,2,0,9,7,8,5] [] [] t86063 = true := by
  decide +kernel
def t86062 : CertTree := (.conflictDup 1 3 9 11)
theorem t86062_ok : checkTreeNode 12 85 11 [1,3,10,6,0,2,0,9,7,8,5] [] [] t86062 = true := by
  decide +kernel
def t86061 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86061_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,0,9,7,8,5] [10] [] t86061 = true := by
  decide +kernel
def t86060 : CertTree := (.dual 10003 [(323,p 0x2641483c618830c2),(967,p 0x1e314824418820c2)] [])
theorem t86060_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,9,10,7,8,5] [] [] t86060 = true := by
  decide +kernel
def t86059 : CertTree := (.dual 15 [(1,p 0x172d0716830941442083c718838c2)] [])
theorem t86059_ok : checkTreeNode 12 85 11 [1,3,0,6,10,2,9,0,7,8,5] [] [] t86059 = true := by
  decide +kernel
def t86058 : CertTree := (.conflictDup 1 3 9 11)
theorem t86058_ok : checkTreeNode 12 85 11 [1,3,10,6,0,2,9,0,7,8,5] [] [] t86058 = true := by
  decide +kernel
def t86057 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86057_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,9,0,7,8,5] [10] [] t86057 = true := by
  decide +kernel
def t86056 : CertTree := (.conflictDup 6 8 8 10)
theorem t86056_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,10,7,9,8,5] [] [] t86056 = true := by
  decide +kernel
def t86055 : CertTree := (.conflictDup 3 5 7 9)
theorem t86055_ok : checkTreeNode 12 85 11 [1,3,0,6,10,2,0,7,9,8,5] [] [] t86055 = true := by
  decide +kernel
def t86054 : CertTree := (.conflictDup 1 3 9 11)
theorem t86054_ok : checkTreeNode 12 85 11 [1,3,10,6,0,2,0,7,9,8,5] [] [] t86054 = true := by
  decide +kernel
def t86053 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86053_ok : checkTreeNode 12 85 11 [1,3,0,6,0,2,0,7,9,8,5] [10] [] t86053 = true := by
  decide +kernel
def t50269 : CertTree := (.branch false t86098 [(2,t86099),(3,t86100),(4,t86101),(7,t86102)])
theorem t50269_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,6,0,9,7,5] [] [] t50269 = true := by
  dsimp only [t50269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86098_ok,t86099_ok,t86100_ok,t86101_ok,t86102_ok]
  decide +kernel
def t50268 : CertTree := (.dual 9999 [(1000,p 0xb94940949c4a4c44f24418820c2),(333,p 0xb94940949c4a4c3cd24418820c2),(667,p 0x4a523491c318818c2)] [])
theorem t50268_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,6,9,0,7,5] [] [] t50268 = true := by
  decide +kernel
def t50267 : CertTree := (.dual 9997 [(370,p 0xbae5a0e29061482913c718838c2),(741,p 0x5d3210710830d1c318818c2),(741,p 0x2e890838b1c318818c2)] [])
theorem t50267_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,6,0,0,7,5] [] [] t50267 = true := by
  decide +kernel
def t50266 : CertTree := (.branch false t86093 [(2,t86094),(4,t86095),(7,t86096),(8,t86097)])
theorem t50266_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,6,0,0,7,5] [] [] t50266 = true := by
  dsimp only [t50266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86093_ok,t86094_ok,t86095_ok,t86096_ok,t86097_ok]
  decide +kernel
def t50265 : CertTree := (.conflictDup 1 3 9 11)
theorem t50265_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,6,0,0,7,5] [] [] t50265 = true := by
  decide +kernel
def t50264 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t50264_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,6,0,0,7,5] [9] [] t50264 = true := by
  decide +kernel
def t50263 : CertTree := (.branch false t86088 [(2,t86089),(3,t86090),(4,t86091),(7,t86092)])
theorem t50263_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,6,0,7,9,5] [] [] t50263 = true := by
  dsimp only [t50263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86088_ok,t86089_ok,t86090_ok,t86091_ok,t86092_ok]
  decide +kernel
def t50262 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t50262_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,6,9,7,0,5] [] [] t50262 = true := by
  decide +kernel
def t50261 : CertTree := (.dual 10003 [(513,p 0x172d492e5a0e2d061282913c718838c2),(256,p 0xb96a493250710830b1c318818c2),(257,p 0x5cb524890838b1c318818c2),(256,p 0x5cb52489083891c318818c2)] [])
theorem t50261_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,6,0,7,0,5] [] [] t50261 = true := by
  decide +kernel
def t50260 : CertTree := (.dual 51 [(2,p 0x172d492e5a0e2d062641483c718838c2),(3,p 0x172d492a4a0e25061e314824418820c2)] [])
theorem t50260_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,6,0,7,0,5] [] [] t50260 = true := by
  decide +kernel
def t50259 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e68841842082102),(1428,p 0x2d4a1a2108)] [])
theorem t50259_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,6,0,7,0,5] [] [] t50259 = true := by
  decide +kernel
def t50258 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t50258_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,6,0,7,0,5] [9] [] t50258 = true := by
  decide +kernel
def t50257 : CertTree := (.branch false t86083 [(2,t86084),(3,t86085),(6,t86086),(7,t86087)])
theorem t50257_ok : checkTreeNode 12 85 10 [1,3,0,0,6,2,0,0,9,7,5] [] [] t50257 = true := by
  dsimp only [t50257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86083_ok,t86084_ok,t86085_ok,t86086_ok,t86087_ok]
  decide +kernel
def t50256 : CertTree := (.branch false t86078 [(2,t86079),(3,t86080),(6,t86081),(8,t86082)])
theorem t50256_ok : checkTreeNode 12 85 10 [1,3,0,0,6,2,0,9,0,7,5] [] [] t50256 = true := by
  dsimp only [t50256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86078_ok,t86079_ok,t86080_ok,t86081_ok,t86082_ok]
  decide +kernel
def t50255 : CertTree := (.dual 9997 [(370,p 0xbae5a0e29061482913c718838c2),(741,p 0x5d3210710830d1c318818c2),(741,p 0x2e890838b1c318818c2)] [])
theorem t50255_ok : checkTreeNode 12 85 10 [1,3,0,0,6,2,9,0,0,7,5] [] [] t50255 = true := by
  decide +kernel
def t50254 : CertTree := (.dual 99 [(3,p 0xbaeb96730a39449c83c618830c2),(5,p 0xbae992730839439c834618830c2)] [])
theorem t50254_ok : checkTreeNode 12 85 10 [1,3,0,9,6,2,0,0,0,7,5] [] [] t50254 = true := by
  decide +kernel
def t50253 : CertTree := (.conflictDup 1 3 9 11)
theorem t50253_ok : checkTreeNode 12 85 10 [1,3,9,0,6,2,0,0,0,7,5] [] [] t50253 = true := by
  decide +kernel
def t50252 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t50252_ok : checkTreeNode 12 85 10 [1,3,0,0,6,2,0,0,0,7,5] [9] [] t50252 = true := by
  decide +kernel
def t50251 : CertTree := (.branch false t86074 [(2,t86075),(4,t86076),(6,t86077)])
theorem t50251_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,9,8,7,5] [] [] t50251 = true := by
  dsimp only [t50251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86074_ok,t86075_ok,t86076_ok,t86077_ok]
  decide +kernel
def t50250 : CertTree := (.branch false t86070 [(2,t86071),(4,t86072),(7,t86073)])
theorem t50250_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,9,0,8,7,5] [] [] t50250 = true := by
  dsimp only [t50250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86070_ok,t86071_ok,t86072_ok,t86073_ok]
  decide +kernel
def t50249 : CertTree := (.conflictDup 3 5 8 10)
theorem t50249_ok : checkTreeNode 12 85 10 [1,3,0,6,9,2,0,0,8,7,5] [] [] t50249 = true := by
  decide +kernel
def t50248 : CertTree := (.conflictDup 1 3 9 11)
theorem t50248_ok : checkTreeNode 12 85 10 [1,3,9,6,0,2,0,0,8,7,5] [] [] t50248 = true := by
  decide +kernel
def t50247 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50247_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,0,8,7,5] [9] [] t50247 = true := by
  decide +kernel
def t50246 : CertTree := (.branch false t86066 [(2,t86067),(4,t86068),(6,t86069)])
theorem t50246_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,8,9,7,5] [] [] t50246 = true := by
  dsimp only [t50246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86066_ok,t86067_ok,t86068_ok,t86069_ok]
  decide +kernel
def t50245 : CertTree := (.dual 10005 [(182,p 0x5cb4a05a4e2d262641483c618830c2),(182,p 0x5cb4a05a4e2d2622414834618830c2),(909,p 0x2e525025271e314824418820c2)] [])
theorem t50245_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,9,8,0,7,5] [] [] t50245 = true := by
  decide +kernel
def t50244 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t50244_ok : checkTreeNode 12 85 10 [1,3,0,6,9,2,0,8,0,7,5] [] [] t50244 = true := by
  decide +kernel
def t50243 : CertTree := (.conflictDup 1 3 9 11)
theorem t50243_ok : checkTreeNode 12 85 10 [1,3,9,6,0,2,0,8,0,7,5] [] [] t50243 = true := by
  decide +kernel
def t50242 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50242_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,8,0,7,5] [9] [] t50242 = true := by
  decide +kernel
def t50241 : CertTree := (.advance 5 7 t86065)
theorem t50241_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,8,0,9,7,5] [] [] t50241 = true := by
  dsimp only [t50241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86065_ok]
  decide +kernel
def t50240 : CertTree := (.dual 10005 [(182,p 0x5cb4a05a4e2d262641483c618830c2),(182,p 0x5cb4a05a4e2d2622414834618830c2),(909,p 0x2e525025271e314824418820c2)] [])
theorem t50240_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,8,9,0,7,5] [] [] t50240 = true := by
  decide +kernel
def t50239 : CertTree := (.dual 9998 [(833,p 0x2eb928388418420a34618830c2),(3334,p 0x264210)] [])
theorem t50239_ok : checkTreeNode 12 85 10 [1,3,0,6,9,2,8,0,0,7,5] [] [] t50239 = true := by
  decide +kernel
def t50238 : CertTree := (.conflictDup 1 3 9 11)
theorem t50238_ok : checkTreeNode 12 85 10 [1,3,9,6,0,2,8,0,0,7,5] [] [] t50238 = true := by
  decide +kernel
def t50237 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t50237_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,8,0,0,7,5] [9] [] t50237 = true := by
  decide +kernel
def t50236 : CertTree := (.branch false t86061 [(2,t86062),(4,t86063),(6,t86064)])
theorem t50236_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,9,7,8,5] [] [] t50236 = true := by
  dsimp only [t50236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86061_ok,t86062_ok,t86063_ok,t86064_ok]
  decide +kernel
def t50235 : CertTree := (.branch false t86057 [(2,t86058),(4,t86059),(7,t86060)])
theorem t50235_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,9,0,7,8,5] [] [] t50235 = true := by
  dsimp only [t50235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86057_ok,t86058_ok,t86059_ok,t86060_ok]
  decide +kernel
def t50234 : CertTree := (.conflictDup 3 5 8 10)
theorem t50234_ok : checkTreeNode 12 85 10 [1,3,0,6,9,2,0,0,7,8,5] [] [] t50234 = true := by
  decide +kernel
def t50233 : CertTree := (.conflictDup 0 3 9 11)
theorem t50233_ok : checkTreeNode 12 85 10 [1,3,9,6,0,2,0,0,7,8,5] [] [] t50233 = true := by
  decide +kernel
def t50232 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50232_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,0,7,8,5] [9] [] t50232 = true := by
  decide +kernel
def t50231 : CertTree := (.branch false t86053 [(2,t86054),(4,t86055),(6,t86056)])
theorem t50231_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,7,9,8,5] [] [] t50231 = true := by
  dsimp only [t50231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86053_ok,t86054_ok,t86055_ok,t86056_ok]
  decide +kernel
def t50230 : CertTree := (.dual 10004 [(263,p 0x5cb4a05a4e2d2626414834618830c2),(176,p 0x5cb4a0524e292622394824418820c2),(965,p 0x1729281e314824418820c2)] [])
theorem t50230_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,9,7,0,8,5] [] [] t50230 = true := by
  decide +kernel
def t50229 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t50229_ok : checkTreeNode 12 85 10 [1,3,0,6,9,2,0,7,0,8,5] [] [] t50229 = true := by
  decide +kernel
def t50228 : CertTree := (.conflictDup 0 3 9 11)
theorem t50228_ok : checkTreeNode 12 85 10 [1,3,9,6,0,2,0,7,0,8,5] [] [] t50228 = true := by
  decide +kernel
def t50227 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50227_ok : checkTreeNode 12 85 10 [1,3,0,6,0,2,0,7,0,8,5] [9] [] t50227 = true := by
  decide +kernel
def t26121 : CertTree := (.branch false t50264 [(2,t50265),(3,t50266),(4,t50267),(7,t50268),(8,t50269)])
theorem t26121_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,6,0,0,7,5] [] [] t26121 = true := by
  dsimp only [t26121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50264_ok,t50265_ok,t50266_ok,t50267_ok,t50268_ok,t50269_ok]
  decide +kernel
def t26120 : CertTree := (.branch false t50258 [(2,t50259),(3,t50260),(4,t50261),(7,t50262),(9,t50263)])
theorem t26120_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,6,0,7,0,5] [] [] t26120 = true := by
  dsimp only [t26120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50258_ok,t50259_ok,t50260_ok,t50261_ok,t50262_ok,t50263_ok]
  decide +kernel
def t26119 : CertTree := (.branch false t50252 [(2,t50253),(3,t50254),(6,t50255),(7,t50256),(8,t50257)])
theorem t26119_ok : checkTreeNode 12 85 9 [1,3,0,0,6,2,0,0,0,7,5] [] [] t26119 = true := by
  dsimp only [t26119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50252_ok,t50253_ok,t50254_ok,t50255_ok,t50256_ok,t50257_ok]
  decide +kernel
def t26118 : CertTree := (.branch false t50247 [(2,t50248),(4,t50249),(6,t50250),(7,t50251)])
theorem t26118_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,0,8,7,5] [] [] t26118 = true := by
  dsimp only [t26118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50247_ok,t50248_ok,t50249_ok,t50250_ok,t50251_ok]
  decide +kernel
def t26117 : CertTree := (.branch false t50242 [(2,t50243),(4,t50244),(6,t50245),(8,t50246)])
theorem t26117_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,8,0,7,5] [] [] t26117 = true := by
  dsimp only [t26117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50242_ok,t50243_ok,t50244_ok,t50245_ok,t50246_ok]
  decide +kernel
def t26116 : CertTree := (.branch false t50237 [(2,t50238),(4,t50239),(7,t50240),(8,t50241)])
theorem t26116_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,8,0,0,7,5] [] [] t26116 = true := by
  dsimp only [t26116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50237_ok,t50238_ok,t50239_ok,t50240_ok,t50241_ok]
  decide +kernel
def t26115 : CertTree := (.dual 12 [(1,p 0xbaea94730839441c834618830c2)] [])
theorem t26115_ok : checkTreeNode 12 85 9 [1,3,0,6,8,2,0,0,0,7,5] [] [] t26115 = true := by
  decide +kernel
def t26114 : CertTree := (.conflictDup 0 3 9 11)
theorem t26114_ok : checkTreeNode 12 85 9 [1,3,8,6,0,2,0,0,0,7,5] [] [] t26114 = true := by
  decide +kernel
def t26113 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26113_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,0,0,7,5] [8] [] t26113 = true := by
  decide +kernel
def t26112 : CertTree := (.branch false t50232 [(2,t50233),(4,t50234),(6,t50235),(7,t50236)])
theorem t26112_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,0,7,8,5] [] [] t26112 = true := by
  dsimp only [t26112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50232_ok,t50233_ok,t50234_ok,t50235_ok,t50236_ok]
  decide +kernel
def t26111 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26111_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,8,7,0,5] [] [] t26111 = true := by
  decide +kernel
def t26110 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t26110_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,8,0,7,0,5] [] [] t26110 = true := by
  decide +kernel
def t26109 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26109_ok : checkTreeNode 12 85 9 [1,3,0,6,8,2,0,0,7,0,5] [] [] t26109 = true := by
  decide +kernel
def t26108 : CertTree := (.dual 10002 [(55,p 0x172d492eb9273111ca40c51862883142),(164,p 0x172d492eb9273111ca40c51852882942),(54,p 0x172d492e990731118a40c51852882942),(765,p 0x5cb524ba641cc3c62902946),(55,p 0x5cb524aa241cc3c62902946),(492,p 0x2e5a924511ce61a2948),(328,p 0x16a5113c7398294a),(218,p 0x5a9444739c294a)] [])
theorem t26108_ok : checkTreeNode 12 85 9 [1,3,8,6,0,2,0,0,7,0,5] [] [] t26108 = true := by
  decide +kernel
def t26107 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26107_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,0,7,0,5] [8] [] t26107 = true := by
  decide +kernel
def t26106 : CertTree := (.branch false t50227 [(2,t50228),(4,t50229),(6,t50230),(8,t50231)])
theorem t26106_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,7,0,8,5] [] [] t26106 = true := by
  dsimp only [t26106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50227_ok,t50228_ok,t50229_ok,t50230_ok,t50231_ok]
  decide +kernel
def t26105 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26105_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,7,8,0,5] [] [] t26105 = true := by
  decide +kernel
def t26104 : CertTree := (.dual 10000 [(286,p 0x175cb4a05a4e2d262241483c618830c2),(285,p 0x175cb4a05a4e292622414834518828c2),(572,p 0xbae525025271a314824418820c2)] [])
theorem t26104_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,8,7,0,0,5] [] [] t26104 = true := by
  decide +kernel
def t26103 : CertTree := (.dual 10001 [(645,p 0x175cb4a0a94730939441c834618830c2),(323,p 0xbae5a5044839839ca2c418820c2),(967,p 0x2a4a52)] [])
theorem t26103_ok : checkTreeNode 12 85 9 [1,3,0,6,8,2,0,7,0,0,5] [] [] t26103 = true := by
  decide +kernel
def t26102 : CertTree := (.dual 50 [(1,p 0x175cb4a0992731120a40e51862883142),(7,p 0x2eb96941120e61e3148)] [])
theorem t26102_ok : checkTreeNode 12 85 9 [1,3,8,6,0,2,0,7,0,0,5] [] [] t26102 = true := by
  decide +kernel
def t26101 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26101_ok : checkTreeNode 12 85 9 [1,3,0,6,0,2,0,7,0,0,5] [8] [] t26101 = true := by
  decide +kernel
def t12872 : CertTree := (.advance 5 7 t26121)
theorem t12872_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,6,0,0,7,5] [] [] t12872 = true := by
  dsimp only [t12872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26121_ok]
  decide +kernel
def t12871 : CertTree := (.advance 5 7 t26120)
theorem t12871_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,6,0,7,0,5] [] [] t12871 = true := by
  dsimp only [t12871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26120_ok]
  decide +kernel
def t12870 : CertTree := (.dual 9999 [(357,p 0x2eb96940b49c5a4c4d13c618830c2),(357,p 0x2eb96940a49c4a4c44d24418820c2),(1072,p 0xba64a503491c318818c2)] [])
theorem t12870_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,6,7,0,0,5] [] [] t12870 = true := by
  decide +kernel
def t12869 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t12869_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,6,0,0,0,5] [] [] t12869 = true := by
  decide +kernel
def t12868 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t12868_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,6,0,0,0,5] [] [] t12868 = true := by
  decide +kernel
def t12867 : CertTree := (.dual 10001 [(1667,p 0x2eba64a0e21061e58841842082102),(1666,p 0x5d32108162108)] [])
theorem t12867_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,6,0,0,0,5] [] [] t12867 = true := by
  decide +kernel
def t12866 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t12866_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,6,0,0,0,5] [7] [] t12866 = true := by
  decide +kernel
def t12865 : CertTree := (.advance 4 6 t26119)
theorem t12865_ok : checkTreeNode 12 85 8 [1,3,0,0,6,2,0,0,0,7,5] [] [] t12865 = true := by
  dsimp only [t12865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26119_ok]
  decide +kernel
def t12864 : CertTree := (.dual 9999 [(104,p 0x2e5a925d72ce614729134618830c2),(625,p 0x2e5a925d528e612728f34618830c2),(417,p 0x1729492678e73091c318818c2),(2604,p 0x5294)] [])
theorem t12864_ok : checkTreeNode 12 85 8 [1,3,0,0,6,2,0,0,7,0,5] [] [] t12864 = true := by
  decide +kernel
def t12863 : CertTree := (.dual 9998 [(714,p 0x2eb96941728e612729134618830c2),(1429,p 0x5494a418c6),(2143,p 0x5294)] [])
theorem t12863_ok : checkTreeNode 12 85 8 [1,3,0,0,6,2,0,7,0,0,5] [] [] t12863 = true := by
  decide +kernel
def t12862 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t12862_ok : checkTreeNode 12 85 8 [1,3,0,0,6,2,7,0,0,0,5] [] [] t12862 = true := by
  decide +kernel
def t12861 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12861_ok : checkTreeNode 12 85 8 [1,3,0,7,6,2,0,0,0,0,5] [] [] t12861 = true := by
  decide +kernel
def t12860 : CertTree := (.dual 9998 [(714,p 0x2ebae992730839478e41862083102),(2857,p 0x2e9a239ce)] [])
theorem t12860_ok : checkTreeNode 12 85 8 [1,3,7,0,6,2,0,0,0,0,5] [] [] t12860 = true := by
  decide +kernel
def t12859 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t12859_ok : checkTreeNode 12 85 8 [1,3,0,0,6,2,0,0,0,0,5] [7] [] t12859 = true := by
  decide +kernel
def t12858 : CertTree := (.branch false t26113 [(2,t26114),(4,t26115),(6,t26116),(7,t26117),(8,t26118)])
theorem t12858_ok : checkTreeNode 12 85 8 [1,3,0,6,0,2,0,0,0,7,5] [] [] t12858 = true := by
  dsimp only [t12858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26113_ok,t26114_ok,t26115_ok,t26116_ok,t26117_ok,t26118_ok]
  decide +kernel
def t12857 : CertTree := (.branch false t26107 [(2,t26108),(4,t26109),(6,t26110),(7,t26111),(9,t26112)])
theorem t12857_ok : checkTreeNode 12 85 8 [1,3,0,6,0,2,0,0,7,0,5] [] [] t12857 = true := by
  dsimp only [t12857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26107_ok,t26108_ok,t26109_ok,t26110_ok,t26111_ok,t26112_ok]
  decide +kernel
def t12856 : CertTree := (.branch false t26101 [(2,t26102),(4,t26103),(6,t26104),(8,t26105),(9,t26106)])
theorem t12856_ok : checkTreeNode 12 85 8 [1,3,0,6,0,2,0,7,0,0,5] [] [] t12856 = true := by
  dsimp only [t12856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26101_ok,t26102_ok,t26103_ok,t26104_ok,t26105_ok,t26106_ok]
  decide +kernel
def t12855 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t12855_ok : checkTreeNode 12 85 8 [1,3,0,6,0,2,7,0,0,0,5] [] [] t12855 = true := by
  decide +kernel
def t12854 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12854_ok : checkTreeNode 12 85 8 [1,3,0,6,7,2,0,0,0,0,5] [] [] t12854 = true := by
  decide +kernel
def t12853 : CertTree := (.dual 10000 [(64,p 0x2ebae990730f18a40c51852882942),(1019,p 0xbaeba641cc3c62902946),(63,p 0xbae9a641cc3c62902946),(128,p 0x5d74d120e61e2948),(382,p 0x5d74511ce61a2948),(382,p 0x5d344739c314a),(64,p 0x55344739c314a),(382,p 0x529444739c294a)] [])
theorem t12853_ok : checkTreeNode 12 85 8 [1,3,7,6,0,2,0,0,0,0,5] [] [] t12853 = true := by
  decide +kernel
def t12852 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t12852_ok : checkTreeNode 12 85 8 [1,3,0,6,0,2,0,0,0,0,5] [7] [] t12852 = true := by
  decide +kernel
def t5601 : CertTree := (.branch false t12866 [(2,t12867),(3,t12868),(4,t12869),(7,t12870),(8,t12871),(9,t12872)])
theorem t5601_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,6,0,0,0,5] [] [] t5601 = true := by
  dsimp only [t5601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12866_ok,t12867_ok,t12868_ok,t12869_ok,t12870_ok,t12871_ok,t12872_ok]
  decide +kernel
def t5600 : CertTree := (.branch false t12859 [(2,t12860),(3,t12861),(6,t12862),(7,t12863),(8,t12864),(9,t12865)])
theorem t5600_ok : checkTreeNode 12 85 7 [1,3,0,0,6,2,0,0,0,0,5] [] [] t5600 = true := by
  dsimp only [t5600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12859_ok,t12860_ok,t12861_ok,t12862_ok,t12863_ok,t12864_ok,t12865_ok]
  decide +kernel
def t5599 : CertTree := (.branch false t12852 [(2,t12853),(4,t12854),(6,t12855),(7,t12856),(8,t12857),(9,t12858)])
theorem t5599_ok : checkTreeNode 12 85 7 [1,3,0,6,0,2,0,0,0,0,5] [] [] t5599 = true := by
  dsimp only [t5599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12852_ok,t12853_ok,t12854_ok,t12855_ok,t12856_ok,t12857_ok,t12858_ok]
  decide +kernel
end Pure12L85
