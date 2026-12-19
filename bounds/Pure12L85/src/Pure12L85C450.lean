import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201704 : CertTree := (.conflictDup 4 6 7 9)
theorem t201704_ok : checkTreeNode 12 85 15 [1,2,0,9,12,8,5,14,6,4,7] [] [] t201704 = true := by
  decide +kernel
def t201703 : CertTree := (.conflictDup 0 3 8 11)
theorem t201703_ok : checkTreeNode 12 85 15 [1,2,14,9,12,8,5,0,6,4,7] [] [] t201703 = true := by
  decide +kernel
def t201702 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201702_ok : checkTreeNode 12 85 15 [1,2,0,9,12,8,5,0,6,4,7] [14] [] t201702 = true := by
  decide +kernel
def t186803 : CertTree := (.branch false t201702 [(2,t201703),(7,t201704)])
theorem t186803_ok : checkTreeNode 12 85 14 [1,2,0,9,12,8,5,0,6,4,7] [] [] t186803 = true := by
  dsimp only [t186803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201702_ok,t201703_ok,t201704_ok]
  decide +kernel
def t186802 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t186802_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,5,13,6,4,7] [] [] t186802 = true := by
  decide +kernel
def t186801 : CertTree := (.conflictDup 2 4 4 6)
theorem t186801_ok : checkTreeNode 12 85 14 [1,2,13,8,12,9,5,0,6,4,7] [] [] t186801 = true := by
  decide +kernel
def t186800 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186800_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,5,0,6,4,7] [13] [] t186800 = true := by
  decide +kernel
def t186799 : CertTree := (.conflictDup 3 6 7 10)
theorem t186799_ok : checkTreeNode 12 85 14 [1,2,0,10,6,9,5,13,8,4,7] [] [] t186799 = true := by
  decide +kernel
def t186798 : CertTree := (.conflictDup 1 3 4 6)
theorem t186798_ok : checkTreeNode 12 85 14 [1,2,13,10,6,9,5,0,8,4,7] [] [] t186798 = true := by
  decide +kernel
def t186797 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186797_ok : checkTreeNode 12 85 14 [1,2,0,10,6,9,5,0,8,4,7] [13] [] t186797 = true := by
  decide +kernel
def t158084 : CertTree := (.conflictDup 6 8 8 11)
theorem t158084_ok : checkTreeNode 12 85 13 [1,2,0,9,0,8,5,12,6,4,7] [] [] t158084 = true := by
  decide +kernel
def t158083 : CertTree := (.advance 5 7 t186803)
theorem t158083_ok : checkTreeNode 12 85 13 [1,2,0,9,12,8,5,0,6,4,7] [] [] t158083 = true := by
  dsimp only [t158083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186803_ok]
  decide +kernel
def t158082 : CertTree := (.dual 10000 [(3333,p 0x132107162948),(3334,p 0x294a)] [])
theorem t158082_ok : checkTreeNode 12 85 13 [1,2,12,9,0,8,5,0,6,4,7] [] [] t158082 = true := by
  decide +kernel
def t158081 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158081_ok : checkTreeNode 12 85 13 [1,2,0,9,0,8,5,0,6,4,7] [12] [] t158081 = true := by
  decide +kernel
def t158080 : CertTree := (.conflictDup 6 8 8 11)
theorem t158080_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,5,12,6,4,7] [] [] t158080 = true := by
  decide +kernel
def t158079 : CertTree := (.branch false t186800 [(2,t186801),(7,t186802)])
theorem t158079_ok : checkTreeNode 12 85 13 [1,2,0,8,12,9,5,0,6,4,7] [] [] t158079 = true := by
  dsimp only [t158079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186800_ok,t186801_ok,t186802_ok]
  decide +kernel
def t158078 : CertTree := (.conflictDup 1 3 5 7)
theorem t158078_ok : checkTreeNode 12 85 13 [1,2,12,8,0,9,5,0,6,4,7] [] [] t158078 = true := by
  decide +kernel
def t158077 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158077_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,5,0,6,4,7] [12] [] t158077 = true := by
  decide +kernel
def t158076 : CertTree := (.branch false t186797 [(2,t186798),(7,t186799)])
theorem t158076_ok : checkTreeNode 12 85 13 [1,2,0,10,6,9,5,0,8,4,7] [] [] t158076 = true := by
  dsimp only [t158076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186797_ok,t186798_ok,t186799_ok]
  decide +kernel
def t158075 : CertTree := (.conflictDup 4 7 7 9)
theorem t158075_ok : checkTreeNode 12 85 13 [1,2,0,6,9,8,5,12,10,4,7] [] [] t158075 = true := by
  decide +kernel
def t158074 : CertTree := (.conflictDup 0 4 8 11)
theorem t158074_ok : checkTreeNode 12 85 13 [1,2,12,6,9,8,5,0,10,4,7] [] [] t158074 = true := by
  decide +kernel
def t158073 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158073_ok : checkTreeNode 12 85 13 [1,2,0,6,9,8,5,0,10,4,7] [12] [] t158073 = true := by
  decide +kernel
def t118406 : CertTree := (.branch false t158081 [(2,t158082),(4,t158083),(7,t158084)])
theorem t118406_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,5,0,6,4,7] [] [] t118406 = true := by
  dsimp only [t118406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158081_ok,t158082_ok,t158083_ok,t158084_ok]
  decide +kernel
def t118405 : CertTree := (.branch false t158077 [(2,t158078),(4,t158079),(7,t158080)])
theorem t118405_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,0,6,4,7] [] [] t118405 = true := by
  dsimp only [t118405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158077_ok,t158078_ok,t158079_ok,t158080_ok]
  decide +kernel
def t118404 : CertTree := (.advance 8 10 t158076)
theorem t118404_ok : checkTreeNode 12 85 12 [1,2,0,10,6,9,5,0,8,4,7] [] [] t118404 = true := by
  dsimp only [t118404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158076_ok]
  decide +kernel
def t118403 : CertTree := (.branch false t158073 [(2,t158074),(7,t158075)])
theorem t118403_ok : checkTreeNode 12 85 12 [1,2,0,6,9,8,5,0,10,4,7] [] [] t118403 = true := by
  dsimp only [t118403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158073_ok,t158074_ok,t158075_ok]
  decide +kernel
def t80798 : CertTree := (.advance 9 11 t118406)
theorem t80798_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,5,0,6,4,7] [] [] t80798 = true := by
  dsimp only [t80798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118406_ok]
  decide +kernel
def t80797 : CertTree := (.advance 9 11 t118405)
theorem t80797_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,0,6,4,7] [] [] t80797 = true := by
  dsimp only [t80797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118405_ok]
  decide +kernel
def t80796 : CertTree := (.conflictDup 4 6 6 8)
theorem t80796_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,5,10,8,4,7] [] [] t80796 = true := by
  decide +kernel
def t80795 : CertTree := (.advance 9 11 t118404)
theorem t80795_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,5,0,8,4,7] [] [] t80795 = true := by
  dsimp only [t80795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118404_ok]
  decide +kernel
def t80794 : CertTree := (.conflictDup 1 3 8 10)
theorem t80794_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,5,0,8,4,7] [] [] t80794 = true := by
  decide +kernel
def t80793 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80793_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,5,0,8,4,7] [10] [] t80793 = true := by
  decide +kernel
def t80792 : CertTree := (.conflictDup 3 5 6 8)
theorem t80792_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,5,10,8,4,7] [] [] t80792 = true := by
  decide +kernel
def t80791 : CertTree := (.conflictDup 3 5 5 7)
theorem t80791_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,5,0,8,4,7] [] [] t80791 = true := by
  decide +kernel
def t80790 : CertTree := (.conflictDup 2 4 8 11)
theorem t80790_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,5,0,8,4,7] [] [] t80790 = true := by
  decide +kernel
def t80789 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80789_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,5,0,8,4,7] [10] [] t80789 = true := by
  decide +kernel
def t80788 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80788_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,10,8,4,7] [] [] t80788 = true := by
  decide +kernel
def t80787 : CertTree := (.conflictDup 4 6 8 11)
theorem t80787_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,5,0,8,4,7] [] [] t80787 = true := by
  decide +kernel
def t80786 : CertTree := (.conflictDup 0 4 8 11)
theorem t80786_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,5,0,8,4,7] [] [] t80786 = true := by
  decide +kernel
def t80785 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80785_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,0,8,4,7] [10] [] t80785 = true := by
  decide +kernel
def t80784 : CertTree := (.advance 9 11 t118403)
theorem t80784_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,0,10,4,7] [] [] t80784 = true := by
  dsimp only [t80784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118403_ok]
  decide +kernel
def t80783 : CertTree := (.conflictDup 3 5 6 8)
theorem t80783_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,10,0,4,7] [] [] t80783 = true := by
  decide +kernel
def t80782 : CertTree := (.conflictDup 0 3 5 7)
theorem t80782_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,5,0,0,4,7] [] [] t80782 = true := by
  decide +kernel
def t80781 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t80781_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,0,0,4,7] [10] [] t80781 = true := by
  decide +kernel
def t45197 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t45197_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,9,6,4,7] [] [] t45197 = true := by
  decide +kernel
def t45196 : CertTree := (.conflictDup 4 6 8 11)
theorem t45196_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,5,0,6,4,7] [] [] t45196 = true := by
  decide +kernel
def t45195 : CertTree := (.advance 8 10 t80798)
theorem t45195_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,5,0,6,4,7] [] [] t45195 = true := by
  dsimp only [t45195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80798_ok]
  decide +kernel
def t45194 : CertTree := (.conflictDup 1 3 9 11)
theorem t45194_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,5,0,6,4,7] [] [] t45194 = true := by
  decide +kernel
def t45193 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t45193_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,0,6,4,7] [9] [] t45193 = true := by
  decide +kernel
def t45192 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45192_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,9,6,4,7] [] [] t45192 = true := by
  decide +kernel
def t45191 : CertTree := (.conflictDup 4 6 8 11)
theorem t45191_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,0,6,4,7] [] [] t45191 = true := by
  decide +kernel
def t45190 : CertTree := (.conflictDup 3 5 8 11)
theorem t45190_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,0,6,4,7] [] [] t45190 = true := by
  decide +kernel
def t45189 : CertTree := (.conflictDup 1 3 9 11)
theorem t45189_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,0,6,4,7] [] [] t45189 = true := by
  decide +kernel
def t45188 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t45188_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,0,6,4,7] [9] [] t45188 = true := by
  decide +kernel
def t45187 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45187_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,9,6,4,7] [] [] t45187 = true := by
  decide +kernel
def t45186 : CertTree := (.advance 8 10 t80797)
theorem t45186_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,5,0,6,4,7] [] [] t45186 = true := by
  dsimp only [t45186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80797_ok]
  decide +kernel
def t45185 : CertTree := (.conflictDup 3 5 8 11)
theorem t45185_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,5,0,6,4,7] [] [] t45185 = true := by
  decide +kernel
def t45184 : CertTree := (.conflictDup 1 3 9 11)
theorem t45184_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,5,0,6,4,7] [] [] t45184 = true := by
  decide +kernel
def t45183 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45183_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,0,6,4,7] [9] [] t45183 = true := by
  decide +kernel
def t45182 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45182_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,9,8,4,7] [] [] t45182 = true := by
  decide +kernel
def t45181 : CertTree := (.branch false t80793 [(2,t80794),(3,t80795),(7,t80796)])
theorem t45181_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,5,0,8,4,7] [] [] t45181 = true := by
  dsimp only [t45181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80793_ok,t80794_ok,t80795_ok,t80796_ok]
  decide +kernel
def t45180 : CertTree := (.branch false t80789 [(2,t80790),(5,t80791),(7,t80792)])
theorem t45180_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,5,0,8,4,7] [] [] t45180 = true := by
  dsimp only [t45180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80789_ok,t80790_ok,t80791_ok,t80792_ok]
  decide +kernel
def t45179 : CertTree := (.conflictDup 1 3 9 11)
theorem t45179_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,5,0,8,4,7] [] [] t45179 = true := by
  decide +kernel
def t45178 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t45178_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,0,8,4,7] [9] [] t45178 = true := by
  decide +kernel
def t45177 : CertTree := (.conflictDup 5 7 8 10)
theorem t45177_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,0,9,4,7] [] [] t45177 = true := by
  decide +kernel
def t45176 : CertTree := (.conflictDup 4 6 6 8)
theorem t45176_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,9,0,4,7] [] [] t45176 = true := by
  decide +kernel
def t45175 : CertTree := (.dual 10006 [(556,p 0x5d72d0716830a41442083c718838c2),(555,p 0xba2420e1c318818c2)] [])
theorem t45175_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,5,0,0,4,7] [] [] t45175 = true := by
  decide +kernel
def t45174 : CertTree := (.conflictDup 1 3 9 11)
theorem t45174_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,5,0,0,4,7] [] [] t45174 = true := by
  decide +kernel
def t45173 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t45173_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,0,0,4,7] [9] [] t45173 = true := by
  decide +kernel
def t45172 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45172_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,9,8,4,7] [] [] t45172 = true := by
  decide +kernel
def t45171 : CertTree := (.branch false t80785 [(2,t80786),(4,t80787),(7,t80788)])
theorem t45171_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,5,0,8,4,7] [] [] t45171 = true := by
  dsimp only [t45171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80785_ok,t80786_ok,t80787_ok,t80788_ok]
  decide +kernel
def t45170 : CertTree := (.dual 9999 [(370,p 0x2e5a0e4c831439882c518828c2),(741,p 0x2e520e44731439882c518828c2)] [])
theorem t45170_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,5,0,8,4,7] [] [] t45170 = true := by
  decide +kernel
def t45169 : CertTree := (.conflictDup 1 3 9 11)
theorem t45169_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,5,0,8,4,7] [] [] t45169 = true := by
  decide +kernel
def t45168 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45168_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,0,8,4,7] [9] [] t45168 = true := by
  decide +kernel
def t45167 : CertTree := (.conflictDup 5 7 8 10)
theorem t45167_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,0,9,4,7] [] [] t45167 = true := by
  decide +kernel
def t45166 : CertTree := (.dual 10000 [(667,p 0x5cb4a0524e25262239482c518828c2),(666,p 0x2e525025271e314824418820c2)] [])
theorem t45166_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,9,0,4,7] [] [] t45166 = true := by
  decide +kernel
def t45165 : CertTree := (.branch false t80781 [(2,t80782),(7,t80783),(8,t80784)])
theorem t45165_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,5,0,0,4,7] [] [] t45165 = true := by
  dsimp only [t45165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80781_ok,t80782_ok,t80783_ok,t80784_ok]
  decide +kernel
def t45164 : CertTree := (.conflictDup 1 3 9 11)
theorem t45164_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,5,0,0,4,7] [] [] t45164 = true := by
  decide +kernel
def t45163 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45163_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,0,0,4,7] [9] [] t45163 = true := by
  decide +kernel
def t22910 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t22910_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,8,6,4,7] [] [] t22910 = true := by
  decide +kernel
def t22909 : CertTree := (.branch false t45193 [(2,t45194),(3,t45195),(4,t45196),(7,t45197)])
theorem t22909_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,0,6,4,7] [] [] t22909 = true := by
  dsimp only [t22909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45193_ok,t45194_ok,t45195_ok,t45196_ok,t45197_ok]
  decide +kernel
def t22908 : CertTree := (.branch false t45188 [(2,t45189),(3,t45190),(5,t45191),(7,t45192)])
theorem t22908_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,0,6,4,7] [] [] t22908 = true := by
  dsimp only [t22908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45188_ok,t45189_ok,t45190_ok,t45191_ok,t45192_ok]
  decide +kernel
def t22907 : CertTree := (.branch false t45183 [(2,t45184),(4,t45185),(5,t45186),(7,t45187)])
theorem t22907_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,0,6,4,7] [] [] t22907 = true := by
  dsimp only [t22907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45183_ok,t45184_ok,t45185_ok,t45186_ok,t45187_ok]
  decide +kernel
def t22906 : CertTree := (.conflictDup 0 3 9 11)
theorem t22906_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,0,6,4,7] [] [] t22906 = true := by
  decide +kernel
def t22905 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22905_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,0,6,4,7] [8] [] t22905 = true := by
  decide +kernel
def t22904 : CertTree := (.branch false t45178 [(2,t45179),(3,t45180),(5,t45181),(7,t45182)])
theorem t22904_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,0,8,4,7] [] [] t22904 = true := by
  dsimp only [t22904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45178_ok,t45179_ok,t45180_ok,t45181_ok,t45182_ok]
  decide +kernel
def t22903 : CertTree := (.dual 9999 [(952,p 0xb96940b49c990628f2c518828c2),(477,p 0x94a478c62891c318818c2)] [])
theorem t22903_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,8,0,4,7] [] [] t22903 = true := by
  decide +kernel
def t22902 : CertTree := (.branch false t45173 [(2,t45174),(3,t45175),(7,t45176),(8,t45177)])
theorem t22902_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,5,0,0,4,7] [] [] t22902 = true := by
  dsimp only [t22902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45173_ok,t45174_ok,t45175_ok,t45176_ok,t45177_ok]
  decide +kernel
def t22901 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t22901_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,5,0,0,4,7] [] [] t22901 = true := by
  decide +kernel
def t22900 : CertTree := (.conflictDup 0 3 9 11)
theorem t22900_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,5,0,0,4,7] [] [] t22900 = true := by
  decide +kernel
def t22899 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22899_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,0,0,4,7] [8] [] t22899 = true := by
  decide +kernel
def t22898 : CertTree := (.branch false t45168 [(2,t45169),(4,t45170),(5,t45171),(7,t45172)])
theorem t22898_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,0,8,4,7] [] [] t22898 = true := by
  dsimp only [t22898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45168_ok,t45169_ok,t45170_ok,t45171_ok,t45172_ok]
  decide +kernel
def t22897 : CertTree := (.dual 10000 [(667,p 0xb96940a49c9a239482c518828c2),(666,p 0xb94940949c89e314824418820c2)] [])
theorem t22897_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,8,0,4,7] [] [] t22897 = true := by
  decide +kernel
def t22896 : CertTree := (.branch false t45163 [(2,t45164),(4,t45165),(7,t45166),(8,t45167)])
theorem t22896_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,5,0,0,4,7] [] [] t22896 = true := by
  dsimp only [t22896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45163_ok,t45164_ok,t45165_ok,t45166_ok,t45167_ok]
  decide +kernel
def t22895 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t22895_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,5,0,0,4,7] [] [] t22895 = true := by
  decide +kernel
def t22894 : CertTree := (.conflictDup 0 3 9 11)
theorem t22894_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,5,0,0,4,7] [] [] t22894 = true := by
  decide +kernel
def t22893 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t22893_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,0,0,4,7] [8] [] t22893 = true := by
  decide +kernel
def t11119 : CertTree := (.branch false t22905 [(2,t22906),(3,t22907),(4,t22908),(5,t22909),(7,t22910)])
theorem t11119_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,6,4,7] [] [] t11119 = true := by
  dsimp only [t11119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22905_ok,t22906_ok,t22907_ok,t22908_ok,t22909_ok,t22910_ok]
  decide +kernel
def t11118 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d6816b39344f34518828c2),(1,p 0x2e5ad42d6916b4113cd2c418820c2),(2,p 0x2e5ad42d6916b4113cd24418820c2),(3,p 0x172d6a16b48f34b1c318818c2),(1,p 0x5cb5a86962108),(15,p 0x5ad6)] [])
theorem t11118_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,7,6,4,0] [] [] t11118 = true := by
  decide +kernel
def t11117 : CertTree := (.dual 10000 [(1333,p 0x5cb5a85ad254941c420c3cd24418820c2),(667,p 0x2e5ad42d6926420e3cb1c318818c2),(667,p 0x172d6a162108)] [])
theorem t11117_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,5,0,6,4,0] [] [] t11117 = true := by
  decide +kernel
def t11116 : CertTree := (.dual 10001 [(417,p 0x5cb5a85ad25ca41c990628f2c518828c2),(416,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(834,p 0x5cb5a85ad24c841c78e628b1c318818c2)] [])
theorem t11116_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,5,0,6,4,0] [] [] t11116 = true := by
  decide +kernel
def t11115 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11115_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,5,0,6,4,0] [] [] t11115 = true := by
  decide +kernel
def t11114 : CertTree := (.conflictDup 0 3 8 10)
theorem t11114_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,5,0,6,4,0] [] [] t11114 = true := by
  decide +kernel
def t11113 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t11113_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,6,4,0] [7] [] t11113 = true := by
  decide +kernel
def t11112 : CertTree := (.conflictDup 5 7 9 11)
theorem t11112_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,0,0,4,7] [] [] t11112 = true := by
  decide +kernel
def t11111 : CertTree := (.conflictDup 5 7 8 10)
theorem t11111_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,0,7,4,0] [] [] t11111 = true := by
  decide +kernel
def t11110 : CertTree := (.dual 9999 [(476,p 0x5cb5a8b96940b49c524c44f34618830c2),(476,p 0x5cb5a8b94940a49c4a4c44d24418820c2),(477,p 0x5cb5a852523491c318818c2)] [])
theorem t11110_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,7,0,4,0] [] [] t11110 = true := by
  decide +kernel
def t11109 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e250610828f34518828c2),(1,p 0x172d6a2e890838b1c318818c2)] [])
theorem t11109_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,5,0,0,4,0] [] [] t11109 = true := by
  decide +kernel
def t11108 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t11108_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,5,0,0,4,0] [] [] t11108 = true := by
  decide +kernel
def t11107 : CertTree := (.dual 9998 [(370,p 0x5cb5a8bae5a0e29062278e41872083902),(2963,p 0xb96b5152108162108),(1111,p 0x2e5ad42108162108)] [])
theorem t11107_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,5,0,0,4,0] [] [] t11107 = true := by
  decide +kernel
def t11106 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c4a0c44f34518828c2),(1,p 0xb96b5175c941c420c3cd2c418820c2),(2,p 0xb96b5175c841c420c3cd24418820c2),(3,p 0x5cb5a8ba2420e34b1c318818c2),(1,p 0x2e5ad42108162108),(15,p 0x5ad6)] [])
theorem t11106_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,0,0,4,0] [7] [] t11106 = true := by
  decide +kernel
def t11105 : CertTree := (.branch false t22899 [(2,t22900),(3,t22901),(5,t22902),(7,t22903),(8,t22904)])
theorem t11105_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,0,0,4,7] [] [] t11105 = true := by
  dsimp only [t11105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22899_ok,t22900_ok,t22901_ok,t22902_ok,t22903_ok,t22904_ok]
  decide +kernel
def t11104 : CertTree := (.dual 10001 [(417,p 0x5cb5a85ad25ca41c990628f2c518828c2),(416,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(834,p 0x5cb5a85ad24c841c78e628b1c318818c2)] [])
theorem t11104_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,0,7,4,0] [] [] t11104 = true := by
  decide +kernel
def t11103 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t11103_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,7,0,4,0] [] [] t11103 = true := by
  decide +kernel
def t11102 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e250610828f34518828c2),(1,p 0x172d6a2e890838b1c318818c2)] [])
theorem t11102_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,5,0,0,4,0] [] [] t11102 = true := by
  decide +kernel
def t11101 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11101_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,5,0,0,4,0] [] [] t11101 = true := by
  decide +kernel
def t11100 : CertTree := (.dual 10000 [(526,p 0x5cb5a8bae5a0e4c831478c41852082902),(527,p 0x5cb5a8aa2420e3c63142908),(3158,p 0x5cb5a899084063182108)] [])
theorem t11100_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,5,0,0,4,0] [] [] t11100 = true := by
  decide +kernel
def t11099 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f34518828c2),(1,p 0xb96b5175c941c88e628d2c418820c2),(2,p 0xb96b5175c841c88e628d24418820c2),(3,p 0xb96b51744841c78c628b1c318818c2),(1,p 0x172d6a1084063182108),(15,p 0x5ad6)] [])
theorem t11099_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,0,0,4,0] [7] [] t11099 = true := by
  decide +kernel
def t11098 : CertTree := (.branch false t22893 [(2,t22894),(4,t22895),(5,t22896),(7,t22897),(8,t22898)])
theorem t11098_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,0,0,4,7] [] [] t11098 = true := by
  dsimp only [t11098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22893_ok,t22894_ok,t22895_ok,t22896_ok,t22897_ok,t22898_ok]
  decide +kernel
def t11097 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11097_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,0,7,4,0] [] [] t11097 = true := by
  decide +kernel
def t11096 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c8a231482c518828c2),(417,p 0x5cb5a8b96940a49c8a2314824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t11096_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,7,0,4,0] [] [] t11096 = true := by
  decide +kernel
def t11095 : CertTree := (.dual 6 [(1,p 0x5cb5a8baa4a0e21061e394824418820c2)] [])
theorem t11095_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,5,0,0,4,0] [] [] t11095 = true := by
  decide +kernel
def t11094 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t11094_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,5,0,0,4,0] [] [] t11094 = true := by
  decide +kernel
def t11093 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4d11ca40c51852882942),(1,p 0x172d6a2eb9283913c62902946),(2,p 0xb96b5175c841c89e3148),(3,p 0xb96b51744841c79a2948),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t11093_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,5,0,0,4,0] [] [] t11093 = true := by
  decide +kernel
def t11092 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c9a2394834518828c2),(1,p 0xb96b5175c941c89e31482c418820c2),(2,p 0xb96b5175c841c89e314824418820c2),(3,p 0xb96b51744841c79a29481c318818c2),(1,p 0x2e5ad421081a294a),(15,p 0x5ad6)] [])
theorem t11092_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,0,0,4,0] [7] [] t11092 = true := by
  decide +kernel
def t4522 : CertTree := (.branch false t11113 [(2,t11114),(3,t11115),(4,t11116),(5,t11117),(7,t11118),(10,t11119)])
theorem t4522_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,6,4,0] [] [] t4522 = true := by
  dsimp only [t4522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11113_ok,t11114_ok,t11115_ok,t11116_ok,t11117_ok,t11118_ok,t11119_ok]
  decide +kernel
def t4521 : CertTree := (.dual 9999 [(476,p 0xb96b5172d2816939544f2c518828c2),(476,p 0xb96b5172d2814939344f2c518828c2),(477,p 0x172d6a12948f2c91c318818c2)] [])
theorem t4521_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,6,0,4,0] [] [] t4521 = true := by
  decide +kernel
def t4520 : CertTree := (.branch false t11106 [(2,t11107),(3,t11108),(4,t11109),(7,t11110),(8,t11111),(10,t11112)])
theorem t4520_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,5,0,0,4,0] [] [] t4520 = true := by
  dsimp only [t4520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11106_ok,t11107_ok,t11108_ok,t11109_ok,t11110_ok,t11111_ok,t11112_ok]
  decide +kernel
def t4519 : CertTree := (.branch false t11099 [(2,t11100),(3,t11101),(5,t11102),(7,t11103),(8,t11104),(10,t11105)])
theorem t4519_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,5,0,0,4,0] [] [] t4519 = true := by
  dsimp only [t4519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11099_ok,t11100_ok,t11101_ok,t11102_ok,t11103_ok,t11104_ok,t11105_ok]
  decide +kernel
def t4518 : CertTree := (.branch false t11092 [(2,t11093),(4,t11094),(5,t11095),(7,t11096),(8,t11097),(10,t11098)])
theorem t4518_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,5,0,0,4,0] [] [] t4518 = true := by
  dsimp only [t4518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11092_ok,t11093_ok,t11094_ok,t11095_ok,t11096_ok,t11097_ok,t11098_ok]
  decide +kernel
end Pure12L85
