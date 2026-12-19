import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226541 : CertTree := (.conflictDup 0 4 6 10)
theorem t226541_ok : checkTreeNode 11 72 16 [1,13,3,9,10,8,15,4,2,5] [] [] t226541 = true := by
  decide +kernel
def t226540 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226540_ok : checkTreeNode 11 72 16 [1,13,3,9,10,8,0,4,2,5] [15] [] t226540 = true := by
  decide +kernel
def t221921 : CertTree := (.conflictDup 0 3 6 9)
theorem t221921_ok : checkTreeNode 11 72 15 [1,14,3,10,9,8,12,4,2,5] [] [] t221921 = true := by
  decide +kernel
def t221920 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t221920_ok : checkTreeNode 11 72 15 [1,0,3,10,9,8,12,4,2,5] [14] [] t221920 = true := by
  decide +kernel
def t221919 : CertTree := (.branch false t226540 [(6,t226541)])
theorem t221919_ok : checkTreeNode 11 72 15 [1,13,3,9,10,8,0,4,2,5] [] [] t221919 = true := by
  dsimp only [t221919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226540_ok,t226541_ok]
  decide +kernel
def t211141 : CertTree := (.branch false t221920 [(1,t221921)])
theorem t211141_ok : checkTreeNode 11 72 14 [1,0,3,10,9,8,12,4,2,5] [] [] t211141 = true := by
  dsimp only [t211141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221920_ok,t221921_ok]
  decide +kernel
def t211140 : CertTree := (.conflictDup 3 5 6 9)
theorem t211140_ok : checkTreeNode 11 72 14 [1,0,3,9,10,8,13,4,2,5] [] [] t211140 = true := by
  decide +kernel
def t211139 : CertTree := (.advance 0 2 t221919)
theorem t211139_ok : checkTreeNode 11 72 14 [1,13,3,9,10,8,0,4,2,5] [] [] t211139 = true := by
  dsimp only [t211139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221919_ok]
  decide +kernel
def t211138 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211138_ok : checkTreeNode 11 72 14 [1,0,3,9,10,8,0,4,2,5] [13] [] t211138 = true := by
  decide +kernel
def t211137 : CertTree := (.conflictDup 3 5 6 8)
theorem t211137_ok : checkTreeNode 11 72 14 [1,0,3,9,8,10,13,4,2,5] [] [] t211137 = true := by
  decide +kernel
def t211136 : CertTree := (.conflictDup 0 3 3 5)
theorem t211136_ok : checkTreeNode 11 72 14 [1,13,3,9,8,10,0,4,2,5] [] [] t211136 = true := by
  decide +kernel
def t211135 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211135_ok : checkTreeNode 11 72 14 [1,0,3,9,8,10,0,4,2,5] [13] [] t211135 = true := by
  decide +kernel
def t190087 : CertTree := (.advance 2 4 t211141)
theorem t190087_ok : checkTreeNode 11 72 13 [1,0,3,10,9,8,12,4,2,5] [] [] t190087 = true := by
  dsimp only [t190087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211141_ok]
  decide +kernel
def t190086 : CertTree := (.conflictDup 0 2 2 4)
theorem t190086_ok : checkTreeNode 11 72 13 [1,12,3,10,9,8,0,4,2,5] [] [] t190086 = true := by
  decide +kernel
def t190085 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190085_ok : checkTreeNode 11 72 13 [1,0,3,10,9,8,0,4,2,5] [12] [] t190085 = true := by
  decide +kernel
def t190084 : CertTree := (.branch false t211138 [(1,t211139),(6,t211140)])
theorem t190084_ok : checkTreeNode 11 72 13 [1,0,3,9,10,8,0,4,2,5] [] [] t190084 = true := by
  dsimp only [t190084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211138_ok,t211139_ok,t211140_ok]
  decide +kernel
def t190083 : CertTree := (.conflictDup 3 5 6 9)
theorem t190083_ok : checkTreeNode 11 72 13 [1,0,3,10,8,9,12,4,2,5] [] [] t190083 = true := by
  decide +kernel
def t190082 : CertTree := (.conflictDup 0 2 2 4)
theorem t190082_ok : checkTreeNode 11 72 13 [1,12,3,10,8,9,0,4,2,5] [] [] t190082 = true := by
  decide +kernel
def t190081 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190081_ok : checkTreeNode 11 72 13 [1,0,3,10,8,9,0,4,2,5] [12] [] t190081 = true := by
  decide +kernel
def t190080 : CertTree := (.branch false t211135 [(1,t211136),(6,t211137)])
theorem t190080_ok : checkTreeNode 11 72 13 [1,0,3,9,8,10,0,4,2,5] [] [] t190080 = true := by
  dsimp only [t190080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211135_ok,t211136_ok,t211137_ok]
  decide +kernel
def t160288 : CertTree := (.branch false t190085 [(1,t190086),(6,t190087)])
theorem t160288_ok : checkTreeNode 11 72 12 [1,0,3,10,9,8,0,4,2,5] [] [] t160288 = true := by
  dsimp only [t160288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190085_ok,t190086_ok,t190087_ok]
  decide +kernel
def t160287 : CertTree := (.advance 2 4 t190084)
theorem t160287_ok : checkTreeNode 11 72 12 [1,0,3,9,10,8,0,4,2,5] [] [] t160287 = true := by
  dsimp only [t160287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190084_ok]
  decide +kernel
def t160286 : CertTree := (.branch false t190081 [(1,t190082),(6,t190083)])
theorem t160286_ok : checkTreeNode 11 72 12 [1,0,3,10,8,9,0,4,2,5] [] [] t160286 = true := by
  dsimp only [t160286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190081_ok,t190082_ok,t190083_ok]
  decide +kernel
def t160285 : CertTree := (.advance 2 4 t190080)
theorem t160285_ok : checkTreeNode 11 72 12 [1,0,3,9,8,10,0,4,2,5] [] [] t160285 = true := by
  dsimp only [t160285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190080_ok]
  decide +kernel
def t124153 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t124153_ok : checkTreeNode 11 72 11 [1,0,4,3,0,9,5,10,2,6] [] [] t124153 = true := by
  decide +kernel
def t124152 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t124152_ok : checkTreeNode 11 72 11 [1,0,4,3,10,9,5,0,2,6] [] [] t124152 = true := by
  decide +kernel
def t124151 : CertTree := (.conflictDup 1 3 5 7)
theorem t124151_ok : checkTreeNode 11 72 11 [1,10,4,3,0,9,5,0,2,6] [] [] t124151 = true := by
  decide +kernel
def t124150 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124150_ok : checkTreeNode 11 72 11 [1,0,4,3,0,9,5,0,2,6] [10] [] t124150 = true := by
  decide +kernel
def t124149 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t124149_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,9,10,2,6] [] [] t124149 = true := by
  decide +kernel
def t124148 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t124148_ok : checkTreeNode 11 72 11 [1,0,4,3,10,5,9,0,2,6] [] [] t124148 = true := by
  decide +kernel
def t124147 : CertTree := (.conflictDup 1 3 5 7)
theorem t124147_ok : checkTreeNode 11 72 11 [1,10,4,3,0,5,9,0,2,6] [] [] t124147 = true := by
  decide +kernel
def t124146 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124146_ok : checkTreeNode 11 72 11 [1,0,4,3,0,5,9,0,2,6] [10] [] t124146 = true := by
  decide +kernel
def t123967 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(476,p 0xd14830e1882),(953,p 0x910830e1882)] [])
theorem t123967_ok : checkTreeNode 11 72 11 [1,0,3,0,9,8,10,4,2,5] [] [] t123967 = true := by
  decide +kernel
def t123966 : CertTree := (.advance 7 10 t160288)
theorem t123966_ok : checkTreeNode 11 72 11 [1,0,3,10,9,8,0,4,2,5] [] [] t123966 = true := by
  dsimp only [t123966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160288_ok]
  decide +kernel
def t123965 : CertTree := (.conflictDup 0 2 7 10)
theorem t123965_ok : checkTreeNode 11 72 11 [1,10,3,0,9,8,0,4,2,5] [] [] t123965 = true := by
  decide +kernel
def t123964 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t123964_ok : checkTreeNode 11 72 11 [1,0,3,0,9,8,0,4,2,5] [10] [] t123964 = true := by
  decide +kernel
def t123963 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t123963_ok : checkTreeNode 11 72 11 [1,0,3,9,0,8,10,4,2,5] [] [] t123963 = true := by
  decide +kernel
def t123962 : CertTree := (.advance 7 10 t160287)
theorem t123962_ok : checkTreeNode 11 72 11 [1,0,3,9,10,8,0,4,2,5] [] [] t123962 = true := by
  dsimp only [t123962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160287_ok]
  decide +kernel
def t123961 : CertTree := (.conflictDup 0 2 7 10)
theorem t123961_ok : checkTreeNode 11 72 11 [1,10,3,9,0,8,0,4,2,5] [] [] t123961 = true := by
  decide +kernel
def t123960 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t123960_ok : checkTreeNode 11 72 11 [1,0,3,9,0,8,0,4,2,5] [10] [] t123960 = true := by
  decide +kernel
def t123959 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t123959_ok : checkTreeNode 11 72 11 [1,0,3,0,8,9,10,4,2,5] [] [] t123959 = true := by
  decide +kernel
def t123958 : CertTree := (.advance 7 10 t160286)
theorem t123958_ok : checkTreeNode 11 72 11 [1,0,3,10,8,9,0,4,2,5] [] [] t123958 = true := by
  dsimp only [t123958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160286_ok]
  decide +kernel
def t123957 : CertTree := (.conflictDup 0 2 7 10)
theorem t123957_ok : checkTreeNode 11 72 11 [1,10,3,0,8,9,0,4,2,5] [] [] t123957 = true := by
  decide +kernel
def t123956 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t123956_ok : checkTreeNode 11 72 11 [1,0,3,0,8,9,0,4,2,5] [10] [] t123956 = true := by
  decide +kernel
def t123955 : CertTree := (.dual 10002 [(417,p 0x4c6314318818c3122082),(625,p 0x1118c50e1882),(1250,p 0xd18c50e1882),(2083,p 0x318c)] [])
theorem t123955_ok : checkTreeNode 11 72 11 [1,0,3,9,8,0,10,4,2,5] [] [] t123955 = true := by
  decide +kernel
def t123954 : CertTree := (.advance 7 10 t160285)
theorem t123954_ok : checkTreeNode 11 72 11 [1,0,3,9,8,10,0,4,2,5] [] [] t123954 = true := by
  dsimp only [t123954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160285_ok]
  decide +kernel
def t123953 : CertTree := (.conflictDup 0 2 7 10)
theorem t123953_ok : checkTreeNode 11 72 11 [1,10,3,9,8,0,0,4,2,5] [] [] t123953 = true := by
  decide +kernel
def t123952 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t123952_ok : checkTreeNode 11 72 11 [1,0,3,9,8,0,0,4,2,5] [10] [] t123952 = true := by
  decide +kernel
def t85317 : CertTree := (.dual 10002 [(833,p 0x99a314818a3122082),(834,p 0x89a314814a3122082)] [])
theorem t85317_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,5,9,2,6] [] [] t85317 = true := by
  decide +kernel
def t85316 : CertTree := (.branch false t124150 [(1,t124151),(4,t124152),(7,t124153)])
theorem t85316_ok : checkTreeNode 11 72 10 [1,0,4,3,0,9,5,0,2,6] [] [] t85316 = true := by
  dsimp only [t85316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124150_ok,t124151_ok,t124152_ok,t124153_ok]
  decide +kernel
def t85315 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t85315_ok : checkTreeNode 11 72 10 [1,0,4,3,9,0,5,0,2,6] [] [] t85315 = true := by
  decide +kernel
def t85314 : CertTree := (.dual 10000 [(3333,p 0x990838f2c52902946),(3334,p 0x318c)] [])
theorem t85314_ok : checkTreeNode 11 72 10 [1,9,4,3,0,0,5,0,2,6] [] [] t85314 = true := by
  decide +kernel
def t85313 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t85313_ok : checkTreeNode 11 72 10 [1,0,4,3,0,0,5,0,2,6] [9] [] t85313 = true := by
  decide +kernel
def t85312 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t85312_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,0,9,2,6] [] [] t85312 = true := by
  decide +kernel
def t85311 : CertTree := (.branch false t124146 [(1,t124147),(4,t124148),(7,t124149)])
theorem t85311_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,9,0,2,6] [] [] t85311 = true := by
  dsimp only [t85311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124146_ok,t124147_ok,t124148_ok,t124149_ok]
  decide +kernel
def t85310 : CertTree := (.dual 10000 [(385,p 0x2aa92730739439c81ce3162882),(1153,p 0x55320e6122082),(385,p 0x39ce)] [])
theorem t85310_ok : checkTreeNode 11 72 10 [1,0,4,3,9,5,0,0,2,6] [] [] t85310 = true := by
  decide +kernel
def t85309 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t85309_ok : checkTreeNode 11 72 10 [1,9,4,3,0,5,0,0,2,6] [] [] t85309 = true := by
  decide +kernel
def t85308 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85308_ok : checkTreeNode 11 72 10 [1,0,4,3,0,5,0,0,2,6] [9] [] t85308 = true := by
  decide +kernel
def t85116 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cd10830e1882),(555,p 0xd14840e1882)] [])
theorem t85116_ok : checkTreeNode 11 72 10 [1,0,3,0,0,8,9,4,2,5] [] [] t85116 = true := by
  decide +kernel
def t85115 : CertTree := (.branch false t123964 [(1,t123965),(3,t123966),(6,t123967)])
theorem t85115_ok : checkTreeNode 11 72 10 [1,0,3,0,9,8,0,4,2,5] [] [] t85115 = true := by
  dsimp only [t85115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123964_ok,t123965_ok,t123966_ok,t123967_ok]
  decide +kernel
def t85114 : CertTree := (.branch false t123960 [(1,t123961),(4,t123962),(6,t123963)])
theorem t85114_ok : checkTreeNode 11 72 10 [1,0,3,9,0,8,0,4,2,5] [] [] t85114 = true := by
  dsimp only [t85114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123960_ok,t123961_ok,t123962_ok,t123963_ok]
  decide +kernel
def t85113 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t85113_ok : checkTreeNode 11 72 10 [1,9,3,0,0,8,0,4,2,5] [] [] t85113 = true := by
  decide +kernel
def t85112 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t85112_ok : checkTreeNode 11 72 10 [1,0,3,0,0,8,0,4,2,5] [9] [] t85112 = true := by
  decide +kernel
def t85111 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t85111_ok : checkTreeNode 11 72 10 [1,0,3,0,8,0,9,4,2,5] [] [] t85111 = true := by
  decide +kernel
def t85110 : CertTree := (.branch false t123956 [(1,t123957),(3,t123958),(6,t123959)])
theorem t85110_ok : checkTreeNode 11 72 10 [1,0,3,0,8,9,0,4,2,5] [] [] t85110 = true := by
  dsimp only [t85110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123956_ok,t123957_ok,t123958_ok,t123959_ok]
  decide +kernel
def t85109 : CertTree := (.branch false t123952 [(1,t123953),(5,t123954),(6,t123955)])
theorem t85109_ok : checkTreeNode 11 72 10 [1,0,3,9,8,0,0,4,2,5] [] [] t85109 = true := by
  dsimp only [t85109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123952_ok,t123953_ok,t123954_ok,t123955_ok]
  decide +kernel
def t85108 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t85108_ok : checkTreeNode 11 72 10 [1,9,3,0,8,0,0,4,2,5] [] [] t85108 = true := by
  decide +kernel
def t85107 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85107_ok : checkTreeNode 11 72 10 [1,0,3,0,8,0,0,4,2,5] [9] [] t85107 = true := by
  decide +kernel
def t85106 : CertTree := (.conflictDup 5 7 7 10)
theorem t85106_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,9,4,2,8] [] [] t85106 = true := by
  decide +kernel
def t85105 : CertTree := (.conflictDup 2 4 4 6)
theorem t85105_ok : checkTreeNode 11 72 10 [1,0,3,9,7,5,0,4,2,8] [] [] t85105 = true := by
  decide +kernel
def t85104 : CertTree := (.conflictDup 0 2 8 10)
theorem t85104_ok : checkTreeNode 11 72 10 [1,9,3,0,7,5,0,4,2,8] [] [] t85104 = true := by
  decide +kernel
def t85103 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85103_ok : checkTreeNode 11 72 10 [1,0,3,0,7,5,0,4,2,8] [9] [] t85103 = true := by
  decide +kernel
def t85102 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t85102_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,9,4,2,8] [] [] t85102 = true := by
  decide +kernel
def t85101 : CertTree := (.conflictDup 3 5 7 10)
theorem t85101_ok : checkTreeNode 11 72 10 [1,0,3,9,5,7,0,4,2,8] [] [] t85101 = true := by
  decide +kernel
def t85100 : CertTree := (.conflictDup 0 2 8 10)
theorem t85100_ok : checkTreeNode 11 72 10 [1,9,3,0,5,7,0,4,2,8] [] [] t85100 = true := by
  decide +kernel
def t85099 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85099_ok : checkTreeNode 11 72 10 [1,0,3,0,5,7,0,4,2,8] [9] [] t85099 = true := by
  decide +kernel
def t51030 : CertTree := (.branch false t85313 [(1,t85314),(4,t85315),(5,t85316),(7,t85317)])
theorem t51030_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,5,0,2,6] [] [] t51030 = true := by
  dsimp only [t51030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85313_ok,t85314_ok,t85315_ok,t85316_ok,t85317_ok]
  decide +kernel
def t51029 : CertTree := (.branch false t85308 [(1,t85309),(4,t85310),(6,t85311),(7,t85312)])
theorem t51029_ok : checkTreeNode 11 72 9 [1,0,4,3,0,5,0,0,2,6] [] [] t51029 = true := by
  dsimp only [t51029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85308_ok,t85309_ok,t85310_ok,t85311_ok,t85312_ok]
  decide +kernel
def t50903 : CertTree := (.dual 10002 [(1429,p 0x133cb14830e1882),(714,p 0xd2cb14830e1882),(714,p 0x34b10840a1082)] [])
theorem t50903_ok : checkTreeNode 11 72 9 [1,0,3,0,0,0,8,4,2,5] [] [] t50903 = true := by
  decide +kernel
def t50902 : CertTree := (.branch false t85112 [(1,t85113),(3,t85114),(4,t85115),(6,t85116)])
theorem t50902_ok : checkTreeNode 11 72 9 [1,0,3,0,0,8,0,4,2,5] [] [] t50902 = true := by
  dsimp only [t50902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85112_ok,t85113_ok,t85114_ok,t85115_ok,t85116_ok]
  decide +kernel
def t50901 : CertTree := (.branch false t85107 [(1,t85108),(3,t85109),(5,t85110),(6,t85111)])
theorem t50901_ok : checkTreeNode 11 72 9 [1,0,3,0,8,0,0,4,2,5] [] [] t50901 = true := by
  dsimp only [t50901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85107_ok,t85108_ok,t85109_ok,t85110_ok,t85111_ok]
  decide +kernel
def t50900 : CertTree := (.conflictDup 2 4 7 10)
theorem t50900_ok : checkTreeNode 11 72 9 [1,0,3,8,0,0,0,4,2,5] [] [] t50900 = true := by
  decide +kernel
def t50899 : CertTree := (.conflictDup 1 3 7 10)
theorem t50899_ok : checkTreeNode 11 72 9 [1,8,3,0,0,0,0,4,2,5] [] [] t50899 = true := by
  decide +kernel
def t50898 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t50898_ok : checkTreeNode 11 72 9 [1,0,3,0,0,0,0,4,2,5] [8] [] t50898 = true := by
  decide +kernel
def t50897 : CertTree := (.conflictDup 5 7 7 10)
theorem t50897_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,8,4,2,7] [] [] t50897 = true := by
  decide +kernel
def t50896 : CertTree := (.conflictDup 4 6 7 10)
theorem t50896_ok : checkTreeNode 11 72 9 [1,0,3,0,8,5,0,4,2,7] [] [] t50896 = true := by
  decide +kernel
def t50895 : CertTree := (.dual 6 [(1,p 0x1324e61a314818a3122082)] [])
theorem t50895_ok : checkTreeNode 11 72 9 [1,0,3,8,0,5,0,4,2,7] [] [] t50895 = true := by
  decide +kernel
def t50894 : CertTree := (.conflictDup 0 2 8 10)
theorem t50894_ok : checkTreeNode 11 72 9 [1,8,3,0,0,5,0,4,2,7] [] [] t50894 = true := by
  decide +kernel
def t50893 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t50893_ok : checkTreeNode 11 72 9 [1,0,3,0,0,5,0,4,2,7] [8] [] t50893 = true := by
  decide +kernel
def t50892 : CertTree := (.branch false t85103 [(1,t85104),(3,t85105),(6,t85106)])
theorem t50892_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,4,2,8] [] [] t50892 = true := by
  dsimp only [t50892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85103_ok,t85104_ok,t85105_ok,t85106_ok]
  decide +kernel
def t50891 : CertTree := (.conflictDup 4 6 6 8)
theorem t50891_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,8,4,2,0] [] [] t50891 = true := by
  decide +kernel
def t50890 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t50890_ok : checkTreeNode 11 72 9 [1,0,3,8,7,5,0,4,2,0] [] [] t50890 = true := by
  decide +kernel
def t50889 : CertTree := (.conflictDup 0 3 4 6)
theorem t50889_ok : checkTreeNode 11 72 9 [1,8,3,0,7,5,0,4,2,0] [] [] t50889 = true := by
  decide +kernel
def t50888 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t50888_ok : checkTreeNode 11 72 9 [1,0,3,0,7,5,0,4,2,0] [8] [] t50888 = true := by
  decide +kernel
def t50887 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t50887_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,8,4,2,7] [] [] t50887 = true := by
  decide +kernel
def t50886 : CertTree := (.conflictDup 4 6 7 10)
theorem t50886_ok : checkTreeNode 11 72 9 [1,0,3,0,5,8,0,4,2,7] [] [] t50886 = true := by
  decide +kernel
def t50885 : CertTree := (.conflictDup 3 5 7 10)
theorem t50885_ok : checkTreeNode 11 72 9 [1,0,3,8,5,0,0,4,2,7] [] [] t50885 = true := by
  decide +kernel
def t50884 : CertTree := (.conflictDup 0 2 8 10)
theorem t50884_ok : checkTreeNode 11 72 9 [1,8,3,0,5,0,0,4,2,7] [] [] t50884 = true := by
  decide +kernel
def t50883 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t50883_ok : checkTreeNode 11 72 9 [1,0,3,0,5,0,0,4,2,7] [8] [] t50883 = true := by
  decide +kernel
def t50882 : CertTree := (.branch false t85099 [(1,t85100),(3,t85101),(6,t85102)])
theorem t50882_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,4,2,8] [] [] t50882 = true := by
  dsimp only [t50882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85099_ok,t85100_ok,t85101_ok,t85102_ok]
  decide +kernel
def t50881 : CertTree := (.conflictDup 4 6 6 8)
theorem t50881_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,8,4,2,0] [] [] t50881 = true := by
  decide +kernel
def t50880 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t50880_ok : checkTreeNode 11 72 9 [1,0,3,8,5,7,0,4,2,0] [] [] t50880 = true := by
  decide +kernel
def t50879 : CertTree := (.conflictDup 0 3 4 6)
theorem t50879_ok : checkTreeNode 11 72 9 [1,8,3,0,5,7,0,4,2,0] [] [] t50879 = true := by
  decide +kernel
def t50878 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t50878_ok : checkTreeNode 11 72 9 [1,0,3,0,5,7,0,4,2,0] [8] [] t50878 = true := by
  decide +kernel
def t26160 : CertTree := (.advance 8 10 t51030)
theorem t26160_ok : checkTreeNode 11 72 8 [1,0,4,3,0,0,5,0,2,6] [] [] t26160 = true := by
  dsimp only [t26160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51030_ok]
  decide +kernel
def t26159 : CertTree := (.advance 8 10 t51029)
theorem t26159_ok : checkTreeNode 11 72 8 [1,0,4,3,0,5,0,0,2,6] [] [] t26159 = true := by
  dsimp only [t26159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51029_ok]
  decide +kernel
def t26103 : CertTree := (.branch false t50898 [(1,t50899),(3,t50900),(4,t50901),(5,t50902),(6,t50903)])
theorem t26103_ok : checkTreeNode 11 72 8 [1,0,3,0,0,0,0,4,2,5] [] [] t26103 = true := by
  dsimp only [t26103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50898_ok,t50899_ok,t50900_ok,t50901_ok,t50902_ok,t50903_ok]
  decide +kernel
def t26102 : CertTree := (.branch false t50893 [(1,t50894),(3,t50895),(4,t50896),(6,t50897)])
theorem t26102_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,4,2,7] [] [] t26102 = true := by
  dsimp only [t26102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50893_ok,t50894_ok,t50895_ok,t50896_ok,t50897_ok]
  decide +kernel
def t26101 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t26101_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,7,4,2,0] [] [] t26101 = true := by
  decide +kernel
def t26100 : CertTree := (.branch false t50888 [(1,t50889),(3,t50890),(6,t50891),(9,t50892)])
theorem t26100_ok : checkTreeNode 11 72 8 [1,0,3,0,7,5,0,4,2,0] [] [] t26100 = true := by
  dsimp only [t26100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50888_ok,t50889_ok,t50890_ok,t50891_ok,t50892_ok]
  decide +kernel
def t26099 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26099_ok : checkTreeNode 11 72 8 [1,0,3,7,0,5,0,4,2,0] [] [] t26099 = true := by
  decide +kernel
def t26098 : CertTree := (.dual 10002 [(556,p 0x15294914a41324e62268c41842082102),(1388,p 0x54a52452904473986922106),(1389,p 0x15294914a40739c6922106)] [])
theorem t26098_ok : checkTreeNode 11 72 8 [1,7,3,0,0,5,0,4,2,0] [] [] t26098 = true := by
  decide +kernel
def t26097 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t26097_ok : checkTreeNode 11 72 8 [1,0,3,0,0,5,0,4,2,0] [7] [] t26097 = true := by
  decide +kernel
def t26096 : CertTree := (.branch false t50883 [(1,t50884),(3,t50885),(5,t50886),(6,t50887)])
theorem t26096_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,4,2,7] [] [] t26096 = true := by
  dsimp only [t26096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50883_ok,t50884_ok,t50885_ok,t50886_ok,t50887_ok]
  decide +kernel
def t26095 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t26095_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,7,4,2,0] [] [] t26095 = true := by
  decide +kernel
def t26094 : CertTree := (.branch false t50878 [(1,t50879),(3,t50880),(6,t50881),(9,t50882)])
theorem t26094_ok : checkTreeNode 11 72 8 [1,0,3,0,5,7,0,4,2,0] [] [] t26094 = true := by
  dsimp only [t26094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50878_ok,t50879_ok,t50880_ok,t50881_ok,t50882_ok]
  decide +kernel
def t26093 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t26093_ok : checkTreeNode 11 72 8 [1,0,3,7,5,0,0,4,2,0] [] [] t26093 = true := by
  decide +kernel
def t26092 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t26092_ok : checkTreeNode 11 72 8 [1,7,3,0,5,0,0,4,2,0] [] [] t26092 = true := by
  decide +kernel
def t26091 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t26091_ok : checkTreeNode 11 72 8 [1,0,3,0,5,0,0,4,2,0] [7] [] t26091 = true := by
  decide +kernel
def t10663 : CertTree := (.advance 2 4 t26160)
theorem t10663_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,5,0,2,6] [] [] t10663 = true := by
  dsimp only [t10663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26160_ok]
  decide +kernel
def t10662 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10662_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,5,6,2,0] [] [] t10662 = true := by
  decide +kernel
def t10661 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10661_ok : checkTreeNode 11 72 7 [1,0,4,3,0,6,5,0,2,0] [] [] t10661 = true := by
  decide +kernel
def t10660 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10660_ok : checkTreeNode 11 72 7 [1,0,4,3,6,0,5,0,2,0] [] [] t10660 = true := by
  decide +kernel
def t10659 : CertTree := (.conflictDup 0 2 2 4)
theorem t10659_ok : checkTreeNode 11 72 7 [1,6,4,3,0,0,5,0,2,0] [] [] t10659 = true := by
  decide +kernel
def t10658 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t10658_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,5,0,2,0] [6] [] t10658 = true := by
  decide +kernel
def t10657 : CertTree := (.advance 2 4 t26159)
theorem t10657_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,0,0,2,6] [] [] t10657 = true := by
  dsimp only [t10657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26159_ok]
  decide +kernel
def t10656 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10656_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,0,6,2,0] [] [] t10656 = true := by
  decide +kernel
def t10655 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10655_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,6,0,2,0] [] [] t10655 = true := by
  decide +kernel
def t10654 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10654_ok : checkTreeNode 11 72 7 [1,0,4,3,6,5,0,0,2,0] [] [] t10654 = true := by
  decide +kernel
def t10653 : CertTree := (.conflictDup 0 2 2 4)
theorem t10653_ok : checkTreeNode 11 72 7 [1,6,4,3,0,5,0,0,2,0] [] [] t10653 = true := by
  decide +kernel
def t10652 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10652_ok : checkTreeNode 11 72 7 [1,0,4,3,0,5,0,0,2,0] [6] [] t10652 = true := by
  decide +kernel
def t10639 : CertTree := (.advance 8 10 t26103)
theorem t10639_ok : checkTreeNode 11 72 7 [1,0,3,0,0,0,0,4,2,5] [] [] t10639 = true := by
  dsimp only [t10639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26103_ok]
  decide +kernel
def t10638 : CertTree := (.branch false t26097 [(1,t26098),(3,t26099),(4,t26100),(6,t26101),(9,t26102)])
theorem t10638_ok : checkTreeNode 11 72 7 [1,0,3,0,0,5,0,4,2,0] [] [] t10638 = true := by
  dsimp only [t10638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26097_ok,t26098_ok,t26099_ok,t26100_ok,t26101_ok,t26102_ok]
  decide +kernel
def t10637 : CertTree := (.branch false t26091 [(1,t26092),(3,t26093),(5,t26094),(6,t26095),(9,t26096)])
theorem t10637_ok : checkTreeNode 11 72 7 [1,0,3,0,5,0,0,4,2,0] [] [] t10637 = true := by
  dsimp only [t10637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26091_ok,t26092_ok,t26093_ok,t26094_ok,t26095_ok,t26096_ok]
  decide +kernel
def t3361 : CertTree := (.conflictDup 2 4 8 10)
theorem t3361_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,0,0,2,5] [] [] t3361 = true := by
  decide +kernel
def t3360 : CertTree := (.conflictDup 2 4 7 9)
theorem t3360_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,0,5,2,0] [] [] t3360 = true := by
  decide +kernel
def t3359 : CertTree := (.branch false t10658 [(1,t10659),(4,t10660),(5,t10661),(7,t10662),(9,t10663)])
theorem t3359_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,5,0,2,0] [] [] t3359 = true := by
  dsimp only [t3359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10658_ok,t10659_ok,t10660_ok,t10661_ok,t10662_ok,t10663_ok]
  decide +kernel
def t3358 : CertTree := (.branch false t10652 [(1,t10653),(4,t10654),(6,t10655),(7,t10656),(9,t10657)])
theorem t3358_ok : checkTreeNode 11 72 6 [1,0,4,3,0,5,0,0,2,0] [] [] t3358 = true := by
  dsimp only [t3358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10652_ok,t10653_ok,t10654_ok,t10655_ok,t10656_ok,t10657_ok]
  decide +kernel
def t3357 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t3357_ok : checkTreeNode 11 72 6 [1,0,4,3,5,0,0,0,2,0] [] [] t3357 = true := by
  decide +kernel
def t3356 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t3356_ok : checkTreeNode 11 72 6 [1,5,4,3,0,0,0,0,2,0] [] [] t3356 = true := by
  decide +kernel
def t3355 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a3162882),(2,p 0x54a524aaa89e314814a3122082),(2,p 0x2a529254f3cd14a40e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t3355_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,0,0,2,0] [5] [] t3355 = true := by
  decide +kernel
def t3346 : CertTree := (.advance 7 9 t10639)
theorem t3346_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,4,2,5] [] [] t3346 = true := by
  dsimp only [t3346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10639_ok]
  decide +kernel
def t3345 : CertTree := (.dual 10001 [(833,p 0x2a5292294814a3913cd1483122082),(834,p 0x2a5292294814a3913cb14830e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t3345_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,5,4,2,0] [] [] t3345 = true := by
  decide +kernel
def t3344 : CertTree := (.advance 7 9 t10638)
theorem t3344_ok : checkTreeNode 11 72 6 [1,0,3,0,0,5,0,4,2,0] [] [] t3344 = true := by
  dsimp only [t3344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10638_ok]
  decide +kernel
def t3343 : CertTree := (.advance 7 9 t10637)
theorem t3343_ok : checkTreeNode 11 72 6 [1,0,3,0,5,0,0,4,2,0] [] [] t3343 = true := by
  dsimp only [t3343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10637_ok]
  decide +kernel
def t3342 : CertTree := (.dual 10002 [(556,p 0x2a529229482a99e314818a3122082),(555,p 0x2a529229482a89a314818a3122082),(556,p 0x2a529229482679a314814a3122082),(3889,p 0x5294)] [])
theorem t3342_ok : checkTreeNode 11 72 6 [1,0,3,5,0,0,0,4,2,0] [] [] t3342 = true := by
  decide +kernel
def t3341 : CertTree := (.conflictDup 0 2 7 9)
theorem t3341_ok : checkTreeNode 11 72 6 [1,5,3,0,0,0,0,4,2,0] [] [] t3341 = true := by
  decide +kernel
def t3340 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t3340_ok : checkTreeNode 11 72 6 [1,0,3,0,0,0,0,4,2,0] [5] [] t3340 = true := by
  decide +kernel
def t744 : CertTree := (.branch false t3355 [(1,t3356),(4,t3357),(5,t3358),(6,t3359),(7,t3360),(9,t3361)])
theorem t744_ok : checkTreeNode 11 72 5 [1,0,4,3,0,0,0,0,2,0] [] [] t744 = true := by
  dsimp only [t744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3355_ok,t3356_ok,t3357_ok,t3358_ok,t3359_ok,t3360_ok,t3361_ok]
  decide +kernel
def t742 : CertTree := (.dual 30 [(1,p 0xa94a4955554472906962882),(2,p 0xa94a4955513c62905922082),(2,p 0xa94a4953cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t742_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,0,0,2,0] [4] [] t742 = true := by
  decide +kernel
def t740 : CertTree := (.branch false t3340 [(1,t3341),(3,t3342),(4,t3343),(5,t3344),(6,t3345),(9,t3346)])
theorem t740_ok : checkTreeNode 11 72 5 [1,0,3,0,0,0,0,4,2,0] [] [] t740 = true := by
  dsimp only [t740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3340_ok,t3341_ok,t3342_ok,t3343_ok,t3344_ok,t3345_ok,t3346_ok]
  decide +kernel
end Pure11L72
