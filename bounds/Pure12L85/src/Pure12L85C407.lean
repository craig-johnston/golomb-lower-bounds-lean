import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207795 : CertTree := (.conflictDup 1 3 8 11)
theorem t207795_ok : checkTreeNode 12 85 15 [3,5,14,1,10,12,9,7,13,4,2] [] [] t207795 = true := by
  decide +kernel
def t207794 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207794_ok : checkTreeNode 12 85 15 [3,5,0,1,10,12,9,7,13,4,2] [14] [] t207794 = true := by
  decide +kernel
def t207793 : CertTree := (.conflictDup 1 3 8 11)
theorem t207793_ok : checkTreeNode 12 85 15 [3,5,14,1,9,12,11,7,13,4,2] [] [] t207793 = true := by
  decide +kernel
def t207792 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207792_ok : checkTreeNode 12 85 15 [3,5,0,1,9,12,11,7,13,4,2] [14] [] t207792 = true := by
  decide +kernel
def t207791 : CertTree := (.conflictDup 3 7 7 11)
theorem t207791_ok : checkTreeNode 12 85 15 [3,5,0,1,11,10,7,14,9,4,2] [] [] t207791 = true := by
  decide +kernel
def t207790 : CertTree := (.conflictDup 2 4 8 11)
theorem t207790_ok : checkTreeNode 12 85 15 [3,5,14,1,11,10,7,0,9,4,2] [] [] t207790 = true := by
  decide +kernel
def t207789 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207789_ok : checkTreeNode 12 85 15 [3,5,0,1,11,10,7,0,9,4,2] [14] [] t207789 = true := by
  decide +kernel
def t207788 : CertTree := (.conflictDup 4 7 7 11)
theorem t207788_ok : checkTreeNode 12 85 15 [3,5,0,1,10,12,7,14,9,4,2] [] [] t207788 = true := by
  decide +kernel
def t207787 : CertTree := (.conflictDup 2 4 8 11)
theorem t207787_ok : checkTreeNode 12 85 15 [3,5,14,1,10,12,7,0,9,4,2] [] [] t207787 = true := by
  decide +kernel
def t207786 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207786_ok : checkTreeNode 12 85 15 [3,5,0,1,10,12,7,0,9,4,2] [14] [] t207786 = true := by
  decide +kernel
def t207785 : CertTree := (.conflictDup 3 7 7 11)
theorem t207785_ok : checkTreeNode 12 85 15 [3,5,0,1,11,7,10,14,9,4,2] [] [] t207785 = true := by
  decide +kernel
def t207784 : CertTree := (.conflictDup 2 4 8 11)
theorem t207784_ok : checkTreeNode 12 85 15 [3,5,14,1,11,7,10,0,9,4,2] [] [] t207784 = true := by
  decide +kernel
def t207783 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207783_ok : checkTreeNode 12 85 15 [3,5,0,1,11,7,10,0,9,4,2] [14] [] t207783 = true := by
  decide +kernel
def t201122 : CertTree := (.conflictDup 5 7 8 11)
theorem t201122_ok : checkTreeNode 12 85 14 [3,5,0,1,11,10,9,7,13,4,2] [] [] t201122 = true := by
  decide +kernel
def t201121 : CertTree := (.conflictDup 1 4 5 7)
theorem t201121_ok : checkTreeNode 12 85 14 [3,5,13,1,11,10,9,7,0,4,2] [] [] t201121 = true := by
  decide +kernel
def t201120 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201120_ok : checkTreeNode 12 85 14 [3,5,0,1,11,10,9,7,0,4,2] [13] [] t201120 = true := by
  decide +kernel
def t201119 : CertTree := (.branch false t207794 [(2,t207795)])
theorem t201119_ok : checkTreeNode 12 85 14 [3,5,0,1,10,12,9,7,13,4,2] [] [] t201119 = true := by
  dsimp only [t201119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207794_ok,t207795_ok]
  decide +kernel
def t201118 : CertTree := (.conflictDup 0 3 5 7)
theorem t201118_ok : checkTreeNode 12 85 14 [3,5,13,1,10,12,9,7,0,4,2] [] [] t201118 = true := by
  decide +kernel
def t201117 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201117_ok : checkTreeNode 12 85 14 [3,5,0,1,10,12,9,7,0,4,2] [13] [] t201117 = true := by
  decide +kernel
def t201116 : CertTree := (.conflictDup 5 7 8 11)
theorem t201116_ok : checkTreeNode 12 85 14 [3,5,0,1,11,9,10,7,13,4,2] [] [] t201116 = true := by
  decide +kernel
def t201115 : CertTree := (.conflictDup 1 4 5 7)
theorem t201115_ok : checkTreeNode 12 85 14 [3,5,13,1,11,9,10,7,0,4,2] [] [] t201115 = true := by
  decide +kernel
def t201114 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201114_ok : checkTreeNode 12 85 14 [3,5,0,1,11,9,10,7,0,4,2] [13] [] t201114 = true := by
  decide +kernel
def t201113 : CertTree := (.branch false t207792 [(2,t207793)])
theorem t201113_ok : checkTreeNode 12 85 14 [3,5,0,1,9,12,11,7,13,4,2] [] [] t201113 = true := by
  dsimp only [t201113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207792_ok,t207793_ok]
  decide +kernel
def t201112 : CertTree := (.conflictDup 1 3 6 8)
theorem t201112_ok : checkTreeNode 12 85 14 [3,5,13,1,9,12,11,7,0,4,2] [] [] t201112 = true := by
  decide +kernel
def t201111 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201111_ok : checkTreeNode 12 85 14 [3,5,0,1,9,12,11,7,0,4,2] [13] [] t201111 = true := by
  decide +kernel
def t201110 : CertTree := (.conflictDup 4 6 6 8)
theorem t201110_ok : checkTreeNode 12 85 14 [3,5,0,1,9,11,13,7,12,4,2] [] [] t201110 = true := by
  decide +kernel
def t201109 : CertTree := (.conflictDup 1 3 8 11)
theorem t201109_ok : checkTreeNode 12 85 14 [3,5,13,1,9,11,0,7,12,4,2] [] [] t201109 = true := by
  decide +kernel
def t201108 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201108_ok : checkTreeNode 12 85 14 [3,5,0,1,9,11,0,7,12,4,2] [13] [] t201108 = true := by
  decide +kernel
def t201107 : CertTree := (.conflictDup 6 8 8 11)
theorem t201107_ok : checkTreeNode 12 85 14 [3,5,0,1,9,11,12,7,13,4,2] [] [] t201107 = true := by
  decide +kernel
def t201106 : CertTree := (.conflictDup 1 4 6 8)
theorem t201106_ok : checkTreeNode 12 85 14 [3,5,13,1,9,11,12,7,0,4,2] [] [] t201106 = true := by
  decide +kernel
def t201105 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201105_ok : checkTreeNode 12 85 14 [3,5,0,1,9,11,12,7,0,4,2] [13] [] t201105 = true := by
  decide +kernel
def t201104 : CertTree := (.branch false t207789 [(2,t207790),(7,t207791)])
theorem t201104_ok : checkTreeNode 12 85 14 [3,5,0,1,11,10,7,0,9,4,2] [] [] t201104 = true := by
  dsimp only [t201104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207789_ok,t207790_ok,t207791_ok]
  decide +kernel
def t201103 : CertTree := (.branch false t207786 [(2,t207787),(7,t207788)])
theorem t201103_ok : checkTreeNode 12 85 14 [3,5,0,1,10,12,7,0,9,4,2] [] [] t201103 = true := by
  dsimp only [t201103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207786_ok,t207787_ok,t207788_ok]
  decide +kernel
def t201102 : CertTree := (.conflictDup 5 7 8 10)
theorem t201102_ok : checkTreeNode 12 85 14 [3,5,0,1,11,10,7,9,13,4,2] [] [] t201102 = true := by
  decide +kernel
def t201101 : CertTree := (.conflictDup 0 3 4 6)
theorem t201101_ok : checkTreeNode 12 85 14 [3,5,13,1,11,10,7,9,0,4,2] [] [] t201101 = true := by
  decide +kernel
def t201100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201100_ok : checkTreeNode 12 85 14 [3,5,0,1,11,10,7,9,0,4,2] [13] [] t201100 = true := by
  decide +kernel
def t201099 : CertTree := (.conflictDup 5 7 8 11)
theorem t201099_ok : checkTreeNode 12 85 14 [3,5,0,1,10,12,7,9,13,4,2] [] [] t201099 = true := by
  decide +kernel
def t201098 : CertTree := (.conflictDup 1 4 5 7)
theorem t201098_ok : checkTreeNode 12 85 14 [3,5,13,1,10,12,7,9,0,4,2] [] [] t201098 = true := by
  decide +kernel
def t201097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201097_ok : checkTreeNode 12 85 14 [3,5,0,1,10,12,7,9,0,4,2] [13] [] t201097 = true := by
  decide +kernel
def t201096 : CertTree := (.conflictDup 6 8 8 10)
theorem t201096_ok : checkTreeNode 12 85 14 [3,5,0,1,11,9,7,10,13,4,2] [] [] t201096 = true := by
  decide +kernel
def t201095 : CertTree := (.conflictDup 0 3 3 6)
theorem t201095_ok : checkTreeNode 12 85 14 [3,5,13,1,11,9,7,10,0,4,2] [] [] t201095 = true := by
  decide +kernel
def t201094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201094_ok : checkTreeNode 12 85 14 [3,5,0,1,11,9,7,10,0,4,2] [13] [] t201094 = true := by
  decide +kernel
def t201093 : CertTree := (.conflictDup 4 7 7 10)
theorem t201093_ok : checkTreeNode 12 85 14 [3,5,0,1,9,12,7,13,11,4,2] [] [] t201093 = true := by
  decide +kernel
def t201092 : CertTree := (.conflictDup 1 4 5 7)
theorem t201092_ok : checkTreeNode 12 85 14 [3,5,13,1,9,12,7,0,11,4,2] [] [] t201092 = true := by
  decide +kernel
def t201091 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201091_ok : checkTreeNode 12 85 14 [3,5,0,1,9,12,7,0,11,4,2] [13] [] t201091 = true := by
  decide +kernel
def t201090 : CertTree := (.conflictDup 5 7 8 11)
theorem t201090_ok : checkTreeNode 12 85 14 [3,5,0,1,9,12,7,11,13,4,2] [] [] t201090 = true := by
  decide +kernel
def t201089 : CertTree := (.conflictDup 1 3 6 8)
theorem t201089_ok : checkTreeNode 12 85 14 [3,5,13,1,9,12,7,11,0,4,2] [] [] t201089 = true := by
  decide +kernel
def t201088 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201088_ok : checkTreeNode 12 85 14 [3,5,0,1,9,12,7,11,0,4,2] [13] [] t201088 = true := by
  decide +kernel
def t201087 : CertTree := (.conflictDup 6 8 8 11)
theorem t201087_ok : checkTreeNode 12 85 14 [3,5,0,1,9,11,7,12,13,4,2] [] [] t201087 = true := by
  decide +kernel
def t201086 : CertTree := (.conflictDup 1 4 6 8)
theorem t201086_ok : checkTreeNode 12 85 14 [3,5,13,1,9,11,7,12,0,4,2] [] [] t201086 = true := by
  decide +kernel
def t201085 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201085_ok : checkTreeNode 12 85 14 [3,5,0,1,9,11,7,12,0,4,2] [13] [] t201085 = true := by
  decide +kernel
def t201084 : CertTree := (.branch false t207783 [(2,t207784),(7,t207785)])
theorem t201084_ok : checkTreeNode 12 85 14 [3,5,0,1,11,7,10,0,9,4,2] [] [] t201084 = true := by
  dsimp only [t201084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207783_ok,t207784_ok,t207785_ok]
  decide +kernel
def t201083 : CertTree := (.conflictDup 5 7 8 11)
theorem t201083_ok : checkTreeNode 12 85 14 [3,5,0,1,10,7,12,9,13,4,2] [] [] t201083 = true := by
  decide +kernel
def t201082 : CertTree := (.conflictDup 0 3 6 8)
theorem t201082_ok : checkTreeNode 12 85 14 [3,5,13,1,10,7,12,9,0,4,2] [] [] t201082 = true := by
  decide +kernel
def t201081 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201081_ok : checkTreeNode 12 85 14 [3,5,0,1,10,7,12,9,0,4,2] [13] [] t201081 = true := by
  decide +kernel
def t201080 : CertTree := (.conflictDup 4 6 8 10)
theorem t201080_ok : checkTreeNode 12 85 14 [3,5,0,1,10,7,9,12,13,4,2] [] [] t201080 = true := by
  decide +kernel
def t201079 : CertTree := (.conflictDup 0 3 6 8)
theorem t201079_ok : checkTreeNode 12 85 14 [3,5,13,1,10,7,9,12,0,4,2] [] [] t201079 = true := by
  decide +kernel
def t201078 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201078_ok : checkTreeNode 12 85 14 [3,5,0,1,10,7,9,12,0,4,2] [13] [] t201078 = true := by
  decide +kernel
def t201077 : CertTree := (.conflictDup 5 7 8 11)
theorem t201077_ok : checkTreeNode 12 85 14 [3,5,0,1,9,7,12,11,13,4,2] [] [] t201077 = true := by
  decide +kernel
def t201076 : CertTree := (.conflictDup 2 5 6 8)
theorem t201076_ok : checkTreeNode 12 85 14 [3,5,13,1,9,7,12,11,0,4,2] [] [] t201076 = true := by
  decide +kernel
def t201075 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201075_ok : checkTreeNode 12 85 14 [3,5,0,1,9,7,12,11,0,4,2] [13] [] t201075 = true := by
  decide +kernel
def t201074 : CertTree := (.conflictDup 3 6 8 10)
theorem t201074_ok : checkTreeNode 12 85 14 [3,5,0,1,9,7,11,12,13,4,2] [] [] t201074 = true := by
  decide +kernel
def t201073 : CertTree := (.conflictDup 2 5 6 8)
theorem t201073_ok : checkTreeNode 12 85 14 [3,5,13,1,9,7,11,12,0,4,2] [] [] t201073 = true := by
  decide +kernel
def t201072 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t201072_ok : checkTreeNode 12 85 14 [3,5,0,1,9,7,11,12,0,4,2] [13] [] t201072 = true := by
  decide +kernel
def t185416 : CertTree := (.conflictDup 5 7 7 9)
theorem t185416_ok : checkTreeNode 12 85 13 [3,5,0,1,0,10,9,12,7,4,2] [] [] t185416 = true := by
  decide +kernel
def t185415 : CertTree := (.conflictDup 3 5 8 11)
theorem t185415_ok : checkTreeNode 12 85 13 [3,5,0,1,12,10,9,0,7,4,2] [] [] t185415 = true := by
  decide +kernel
def t185414 : CertTree := (.conflictDup 2 4 8 11)
theorem t185414_ok : checkTreeNode 12 85 13 [3,5,12,1,0,10,9,0,7,4,2] [] [] t185414 = true := by
  decide +kernel
def t185413 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185413_ok : checkTreeNode 12 85 13 [3,5,0,1,0,10,9,0,7,4,2] [12] [] t185413 = true := by
  decide +kernel
def t185412 : CertTree := (.conflictDup 5 7 7 9)
theorem t185412_ok : checkTreeNode 12 85 13 [3,5,0,1,0,9,10,12,7,4,2] [] [] t185412 = true := by
  decide +kernel
def t185411 : CertTree := (.conflictDup 3 5 8 11)
theorem t185411_ok : checkTreeNode 12 85 13 [3,5,0,1,12,9,10,0,7,4,2] [] [] t185411 = true := by
  decide +kernel
def t185410 : CertTree := (.conflictDup 2 4 8 11)
theorem t185410_ok : checkTreeNode 12 85 13 [3,5,12,1,0,9,10,0,7,4,2] [] [] t185410 = true := by
  decide +kernel
def t185409 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185409_ok : checkTreeNode 12 85 13 [3,5,0,1,0,9,10,0,7,4,2] [12] [] t185409 = true := by
  decide +kernel
def t185408 : CertTree := (.branch false t201120 [(2,t201121),(8,t201122)])
theorem t185408_ok : checkTreeNode 12 85 13 [3,5,0,1,11,10,9,7,0,4,2] [] [] t185408 = true := by
  dsimp only [t185408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201120_ok,t201121_ok,t201122_ok]
  decide +kernel
def t185407 : CertTree := (.conflictDup 6 8 8 10)
theorem t185407_ok : checkTreeNode 12 85 13 [3,5,0,1,10,0,9,7,12,4,2] [] [] t185407 = true := by
  decide +kernel
def t185406 : CertTree := (.branch false t201117 [(2,t201118),(8,t201119)])
theorem t185406_ok : checkTreeNode 12 85 13 [3,5,0,1,10,12,9,7,0,4,2] [] [] t185406 = true := by
  dsimp only [t185406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201117_ok,t201118_ok,t201119_ok]
  decide +kernel
def t185405 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t185405_ok : checkTreeNode 12 85 13 [3,5,12,1,10,0,9,7,0,4,2] [] [] t185405 = true := by
  decide +kernel
def t185404 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185404_ok : checkTreeNode 12 85 13 [3,5,0,1,10,0,9,7,0,4,2] [12] [] t185404 = true := by
  decide +kernel
def t185403 : CertTree := (.conflictDup 4 6 7 10)
theorem t185403_ok : checkTreeNode 12 85 13 [3,5,0,1,12,9,11,7,10,4,2] [] [] t185403 = true := by
  decide +kernel
def t185402 : CertTree := (.conflictDup 0 4 7 10)
theorem t185402_ok : checkTreeNode 12 85 13 [3,5,12,1,0,9,11,7,10,4,2] [] [] t185402 = true := by
  decide +kernel
def t185401 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185401_ok : checkTreeNode 12 85 13 [3,5,0,1,0,9,11,7,10,4,2] [12] [] t185401 = true := by
  decide +kernel
def t185400 : CertTree := (.branch false t201114 [(2,t201115),(8,t201116)])
theorem t185400_ok : checkTreeNode 12 85 13 [3,5,0,1,11,9,10,7,0,4,2] [] [] t185400 = true := by
  dsimp only [t185400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201114_ok,t201115_ok,t201116_ok]
  decide +kernel
def t185399 : CertTree := (.conflictDup 4 6 7 9)
theorem t185399_ok : checkTreeNode 12 85 13 [3,5,0,1,10,9,0,7,12,4,2] [] [] t185399 = true := by
  decide +kernel
def t185398 : CertTree := (.conflictDup 4 6 6 8)
theorem t185398_ok : checkTreeNode 12 85 13 [3,5,0,1,10,9,12,7,0,4,2] [] [] t185398 = true := by
  decide +kernel
def t185397 : CertTree := (.conflictDup 0 3 3 6)
theorem t185397_ok : checkTreeNode 12 85 13 [3,5,12,1,10,9,0,7,0,4,2] [] [] t185397 = true := by
  decide +kernel
def t185396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185396_ok : checkTreeNode 12 85 13 [3,5,0,1,10,9,0,7,0,4,2] [12] [] t185396 = true := by
  decide +kernel
def t185395 : CertTree := (.conflictDup 6 8 8 11)
theorem t185395_ok : checkTreeNode 12 85 13 [3,5,0,1,9,0,11,7,12,4,2] [] [] t185395 = true := by
  decide +kernel
def t185394 : CertTree := (.branch false t201111 [(2,t201112),(8,t201113)])
theorem t185394_ok : checkTreeNode 12 85 13 [3,5,0,1,9,12,11,7,0,4,2] [] [] t185394 = true := by
  dsimp only [t185394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201111_ok,t201112_ok,t201113_ok]
  decide +kernel
def t185393 : CertTree := (.conflictDup 1 4 6 8)
theorem t185393_ok : checkTreeNode 12 85 13 [3,5,12,1,9,0,11,7,0,4,2] [] [] t185393 = true := by
  decide +kernel
def t185392 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185392_ok : checkTreeNode 12 85 13 [3,5,0,1,9,0,11,7,0,4,2] [12] [] t185392 = true := by
  decide +kernel
def t185391 : CertTree := (.branch false t201108 [(2,t201109),(6,t201110)])
theorem t185391_ok : checkTreeNode 12 85 13 [3,5,0,1,9,11,0,7,12,4,2] [] [] t185391 = true := by
  dsimp only [t185391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201108_ok,t201109_ok,t201110_ok]
  decide +kernel
def t185390 : CertTree := (.branch false t201105 [(2,t201106),(8,t201107)])
theorem t185390_ok : checkTreeNode 12 85 13 [3,5,0,1,9,11,12,7,0,4,2] [] [] t185390 = true := by
  dsimp only [t185390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201105_ok,t201106_ok,t201107_ok]
  decide +kernel
def t185389 : CertTree := (.conflictDup 0 3 4 6)
theorem t185389_ok : checkTreeNode 12 85 13 [3,5,12,1,9,11,0,7,0,4,2] [] [] t185389 = true := by
  decide +kernel
def t185388 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185388_ok : checkTreeNode 12 85 13 [3,5,0,1,9,11,0,7,0,4,2] [12] [] t185388 = true := by
  decide +kernel
def t185387 : CertTree := (.advance 8 10 t201104)
theorem t185387_ok : checkTreeNode 12 85 13 [3,5,0,1,11,10,7,0,9,4,2] [] [] t185387 = true := by
  dsimp only [t185387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201104_ok]
  decide +kernel
def t185386 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t185386_ok : checkTreeNode 12 85 13 [3,5,0,1,10,0,7,12,9,4,2] [] [] t185386 = true := by
  decide +kernel
def t185385 : CertTree := (.advance 8 10 t201103)
theorem t185385_ok : checkTreeNode 12 85 13 [3,5,0,1,10,12,7,0,9,4,2] [] [] t185385 = true := by
  dsimp only [t185385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201103_ok]
  decide +kernel
def t185384 : CertTree := (.conflictDup 2 4 8 10)
theorem t185384_ok : checkTreeNode 12 85 13 [3,5,12,1,10,0,7,0,9,4,2] [] [] t185384 = true := by
  decide +kernel
def t185383 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185383_ok : checkTreeNode 12 85 13 [3,5,0,1,10,0,7,0,9,4,2] [12] [] t185383 = true := by
  decide +kernel
def t185382 : CertTree := (.branch false t201100 [(2,t201101),(8,t201102)])
theorem t185382_ok : checkTreeNode 12 85 13 [3,5,0,1,11,10,7,9,0,4,2] [] [] t185382 = true := by
  dsimp only [t185382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201100_ok,t201101_ok,t201102_ok]
  decide +kernel
def t185381 : CertTree := (.conflictDup 6 8 8 10)
theorem t185381_ok : checkTreeNode 12 85 13 [3,5,0,1,10,0,7,9,12,4,2] [] [] t185381 = true := by
  decide +kernel
def t185380 : CertTree := (.branch false t201097 [(2,t201098),(8,t201099)])
theorem t185380_ok : checkTreeNode 12 85 13 [3,5,0,1,10,12,7,9,0,4,2] [] [] t185380 = true := by
  dsimp only [t185380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201097_ok,t201098_ok,t201099_ok]
  decide +kernel
def t185379 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t185379_ok : checkTreeNode 12 85 13 [3,5,12,1,10,0,7,9,0,4,2] [] [] t185379 = true := by
  decide +kernel
def t185378 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185378_ok : checkTreeNode 12 85 13 [3,5,0,1,10,0,7,9,0,4,2] [12] [] t185378 = true := by
  decide +kernel
def t185377 : CertTree := (.branch false t201094 [(2,t201095),(8,t201096)])
theorem t185377_ok : checkTreeNode 12 85 13 [3,5,0,1,11,9,7,10,0,4,2] [] [] t185377 = true := by
  dsimp only [t185377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201094_ok,t201095_ok,t201096_ok]
  decide +kernel
def t185376 : CertTree := (.conflictDup 5 7 8 10)
theorem t185376_ok : checkTreeNode 12 85 13 [3,5,0,1,10,9,7,0,12,4,2] [] [] t185376 = true := by
  decide +kernel
def t185375 : CertTree := (.conflictDup 4 6 6 8)
theorem t185375_ok : checkTreeNode 12 85 13 [3,5,0,1,10,9,7,12,0,4,2] [] [] t185375 = true := by
  decide +kernel
def t185374 : CertTree := (.conflictDup 0 3 3 6)
theorem t185374_ok : checkTreeNode 12 85 13 [3,5,12,1,10,9,7,0,0,4,2] [] [] t185374 = true := by
  decide +kernel
def t185373 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185373_ok : checkTreeNode 12 85 13 [3,5,0,1,10,9,7,0,0,4,2] [12] [] t185373 = true := by
  decide +kernel
def t185372 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t185372_ok : checkTreeNode 12 85 13 [3,5,0,1,9,0,7,12,11,4,2] [] [] t185372 = true := by
  decide +kernel
def t185371 : CertTree := (.branch false t201091 [(2,t201092),(7,t201093)])
theorem t185371_ok : checkTreeNode 12 85 13 [3,5,0,1,9,12,7,0,11,4,2] [] [] t185371 = true := by
  dsimp only [t185371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201091_ok,t201092_ok,t201093_ok]
  decide +kernel
def t185370 : CertTree := (.conflictDup 1 3 8 11)
theorem t185370_ok : checkTreeNode 12 85 13 [3,5,12,1,9,0,7,0,11,4,2] [] [] t185370 = true := by
  decide +kernel
def t185369 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185369_ok : checkTreeNode 12 85 13 [3,5,0,1,9,0,7,0,11,4,2] [12] [] t185369 = true := by
  decide +kernel
def t185368 : CertTree := (.conflictDup 6 8 8 11)
theorem t185368_ok : checkTreeNode 12 85 13 [3,5,0,1,9,0,7,11,12,4,2] [] [] t185368 = true := by
  decide +kernel
def t185367 : CertTree := (.branch false t201088 [(2,t201089),(8,t201090)])
theorem t185367_ok : checkTreeNode 12 85 13 [3,5,0,1,9,12,7,11,0,4,2] [] [] t185367 = true := by
  dsimp only [t185367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201088_ok,t201089_ok,t201090_ok]
  decide +kernel
def t185366 : CertTree := (.conflictDup 1 4 6 8)
theorem t185366_ok : checkTreeNode 12 85 13 [3,5,12,1,9,0,7,11,0,4,2] [] [] t185366 = true := by
  decide +kernel
def t185365 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185365_ok : checkTreeNode 12 85 13 [3,5,0,1,9,0,7,11,0,4,2] [12] [] t185365 = true := by
  decide +kernel
def t185364 : CertTree := (.conflictDup 5 7 8 11)
theorem t185364_ok : checkTreeNode 12 85 13 [3,5,0,1,9,11,7,0,12,4,2] [] [] t185364 = true := by
  decide +kernel
def t185363 : CertTree := (.branch false t201085 [(2,t201086),(8,t201087)])
theorem t185363_ok : checkTreeNode 12 85 13 [3,5,0,1,9,11,7,12,0,4,2] [] [] t185363 = true := by
  dsimp only [t185363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201085_ok,t201086_ok,t201087_ok]
  decide +kernel
def t185362 : CertTree := (.conflictDup 1 4 5 7)
theorem t185362_ok : checkTreeNode 12 85 13 [3,5,12,1,9,11,7,0,0,4,2] [] [] t185362 = true := by
  decide +kernel
def t185361 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185361_ok : checkTreeNode 12 85 13 [3,5,0,1,9,11,7,0,0,4,2] [12] [] t185361 = true := by
  decide +kernel
def t185360 : CertTree := (.conflictDup 3 5 8 10)
theorem t185360_ok : checkTreeNode 12 85 13 [3,5,0,1,12,7,11,10,9,4,2] [] [] t185360 = true := by
  decide +kernel
def t185359 : CertTree := (.conflictDup 2 4 8 10)
theorem t185359_ok : checkTreeNode 12 85 13 [3,5,12,1,0,7,11,10,9,4,2] [] [] t185359 = true := by
  decide +kernel
def t185358 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185358_ok : checkTreeNode 12 85 13 [3,5,0,1,0,7,11,10,9,4,2] [12] [] t185358 = true := by
  decide +kernel
def t185357 : CertTree := (.conflictDup 3 5 8 10)
theorem t185357_ok : checkTreeNode 12 85 13 [3,5,0,1,12,7,10,11,9,4,2] [] [] t185357 = true := by
  decide +kernel
def t185356 : CertTree := (.conflictDup 2 4 8 10)
theorem t185356_ok : checkTreeNode 12 85 13 [3,5,12,1,0,7,10,11,9,4,2] [] [] t185356 = true := by
  decide +kernel
def t185355 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185355_ok : checkTreeNode 12 85 13 [3,5,0,1,0,7,10,11,9,4,2] [12] [] t185355 = true := by
  decide +kernel
def t185354 : CertTree := (.advance 8 10 t201084)
theorem t185354_ok : checkTreeNode 12 85 13 [3,5,0,1,11,7,10,0,9,4,2] [] [] t185354 = true := by
  dsimp only [t185354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201084_ok]
  decide +kernel
def t185353 : CertTree := (.dual 10003 [(1429,p 0x2239cc2c418820c2),(5714,p 0x39ce)] [])
theorem t185353_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,0,12,9,4,2] [] [] t185353 = true := by
  decide +kernel
def t185352 : CertTree := (.dual 2 [(1,p 0x842020c6),(1,p 0x4210)] [])
theorem t185352_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,12,0,9,4,2] [] [] t185352 = true := by
  decide +kernel
def t185351 : CertTree := (.conflictDup 2 4 8 10)
theorem t185351_ok : checkTreeNode 12 85 13 [3,5,12,1,10,7,0,0,9,4,2] [] [] t185351 = true := by
  decide +kernel
def t185350 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t185350_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,0,0,9,4,2] [12] [] t185350 = true := by
  decide +kernel
def t185349 : CertTree := (.conflictDup 4 6 7 9)
theorem t185349_ok : checkTreeNode 12 85 13 [3,5,0,1,12,7,11,9,10,4,2] [] [] t185349 = true := by
  decide +kernel
def t185348 : CertTree := (.conflictDup 0 3 6 8)
theorem t185348_ok : checkTreeNode 12 85 13 [3,5,12,1,0,7,11,9,10,4,2] [] [] t185348 = true := by
  decide +kernel
def t185347 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185347_ok : checkTreeNode 12 85 13 [3,5,0,1,0,7,11,9,10,4,2] [12] [] t185347 = true := by
  decide +kernel
def t185346 : CertTree := (.conflictDup 3 6 8 11)
theorem t185346_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,0,9,12,4,2] [] [] t185346 = true := by
  decide +kernel
def t185345 : CertTree := (.branch false t201081 [(2,t201082),(8,t201083)])
theorem t185345_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,12,9,0,4,2] [] [] t185345 = true := by
  dsimp only [t185345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201081_ok,t201082_ok,t201083_ok]
  decide +kernel
def t185344 : CertTree := (.conflictDup 1 3 4 6)
theorem t185344_ok : checkTreeNode 12 85 13 [3,5,12,1,10,7,0,9,0,4,2] [] [] t185344 = true := by
  decide +kernel
def t185343 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185343_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,0,9,0,4,2] [12] [] t185343 = true := by
  decide +kernel
def t185342 : CertTree := (.conflictDup 4 6 6 8)
theorem t185342_ok : checkTreeNode 12 85 13 [3,5,0,1,12,7,9,10,11,4,2] [] [] t185342 = true := by
  decide +kernel
def t185341 : CertTree := (.conflictDup 1 3 8 11)
theorem t185341_ok : checkTreeNode 12 85 13 [3,5,12,1,0,7,9,10,11,4,2] [] [] t185341 = true := by
  decide +kernel
def t185340 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185340_ok : checkTreeNode 12 85 13 [3,5,0,1,0,7,9,10,11,4,2] [12] [] t185340 = true := by
  decide +kernel
def t185339 : CertTree := (.conflictDup 3 6 8 11)
theorem t185339_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,9,0,12,4,2] [] [] t185339 = true := by
  decide +kernel
def t185338 : CertTree := (.branch false t201078 [(2,t201079),(8,t201080)])
theorem t185338_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,9,12,0,4,2] [] [] t185338 = true := by
  dsimp only [t185338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201078_ok,t201079_ok,t201080_ok]
  decide +kernel
def t185337 : CertTree := (.conflictDup 1 3 4 6)
theorem t185337_ok : checkTreeNode 12 85 13 [3,5,12,1,10,7,9,0,0,4,2] [] [] t185337 = true := by
  decide +kernel
def t185336 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185336_ok : checkTreeNode 12 85 13 [3,5,0,1,10,7,9,0,0,4,2] [12] [] t185336 = true := by
  decide +kernel
def t185335 : CertTree := (.conflictDup 4 6 8 10)
theorem t185335_ok : checkTreeNode 12 85 13 [3,5,0,1,9,7,0,11,12,4,2] [] [] t185335 = true := by
  decide +kernel
def t185334 : CertTree := (.branch false t201075 [(2,t201076),(8,t201077)])
theorem t185334_ok : checkTreeNode 12 85 13 [3,5,0,1,9,7,12,11,0,4,2] [] [] t185334 = true := by
  dsimp only [t185334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201075_ok,t201076_ok,t201077_ok]
  decide +kernel
def t185333 : CertTree := (.conflictDup 1 3 3 6)
theorem t185333_ok : checkTreeNode 12 85 13 [3,5,12,1,9,7,0,11,0,4,2] [] [] t185333 = true := by
  decide +kernel
def t185332 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185332_ok : checkTreeNode 12 85 13 [3,5,0,1,9,7,0,11,0,4,2] [12] [] t185332 = true := by
  decide +kernel
def t185331 : CertTree := (.conflictDup 5 7 8 11)
theorem t185331_ok : checkTreeNode 12 85 13 [3,5,0,1,9,7,11,0,12,4,2] [] [] t185331 = true := by
  decide +kernel
def t185330 : CertTree := (.branch false t201072 [(2,t201073),(8,t201074)])
theorem t185330_ok : checkTreeNode 12 85 13 [3,5,0,1,9,7,11,12,0,4,2] [] [] t185330 = true := by
  dsimp only [t185330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201072_ok,t201073_ok,t201074_ok]
  decide +kernel
def t185329 : CertTree := (.conflictDup 1 4 5 7)
theorem t185329_ok : checkTreeNode 12 85 13 [3,5,12,1,9,7,11,0,0,4,2] [] [] t185329 = true := by
  decide +kernel
def t185328 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185328_ok : checkTreeNode 12 85 13 [3,5,0,1,9,7,11,0,0,4,2] [12] [] t185328 = true := by
  decide +kernel
def t156565 : CertTree := (.branch false t185413 [(2,t185414),(4,t185415),(7,t185416)])
theorem t156565_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,9,0,7,4,2] [] [] t156565 = true := by
  dsimp only [t156565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185413_ok,t185414_ok,t185415_ok,t185416_ok]
  decide +kernel
def t156564 : CertTree := (.branch false t185409 [(2,t185410),(4,t185411),(7,t185412)])
theorem t156564_ok : checkTreeNode 12 85 12 [3,5,0,1,0,9,10,0,7,4,2] [] [] t156564 = true := by
  dsimp only [t156564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185409_ok,t185410_ok,t185411_ok,t185412_ok]
  decide +kernel
def t156563 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t156563_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,9,7,11,4,2] [] [] t156563 = true := by
  decide +kernel
def t156562 : CertTree := (.advance 3 5 t185408)
theorem t156562_ok : checkTreeNode 12 85 12 [3,5,0,1,11,10,9,7,0,4,2] [] [] t156562 = true := by
  dsimp only [t156562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185408_ok]
  decide +kernel
def t156561 : CertTree := (.conflictDup 1 3 6 8)
theorem t156561_ok : checkTreeNode 12 85 12 [3,5,11,1,0,10,9,7,0,4,2] [] [] t156561 = true := by
  decide +kernel
def t156560 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156560_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,9,7,0,4,2] [11] [] t156560 = true := by
  decide +kernel
def t156559 : CertTree := (.branch false t185404 [(2,t185405),(5,t185406),(8,t185407)])
theorem t156559_ok : checkTreeNode 12 85 12 [3,5,0,1,10,0,9,7,0,4,2] [] [] t156559 = true := by
  dsimp only [t156559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185404_ok,t185405_ok,t185406_ok,t185407_ok]
  decide +kernel
def t156558 : CertTree := (.branch false t185401 [(2,t185402),(4,t185403)])
theorem t156558_ok : checkTreeNode 12 85 12 [3,5,0,1,0,9,11,7,10,4,2] [] [] t156558 = true := by
  dsimp only [t156558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185401_ok,t185402_ok,t185403_ok]
  decide +kernel
def t156557 : CertTree := (.conflictDup 3 6 7 10)
theorem t156557_ok : checkTreeNode 12 85 12 [3,5,0,1,11,9,0,7,10,4,2] [] [] t156557 = true := by
  decide +kernel
def t156556 : CertTree := (.conflictDup 1 3 8 11)
theorem t156556_ok : checkTreeNode 12 85 12 [3,5,11,1,0,9,0,7,10,4,2] [] [] t156556 = true := by
  decide +kernel
def t156555 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156555_ok : checkTreeNode 12 85 12 [3,5,0,1,0,9,0,7,10,4,2] [11] [] t156555 = true := by
  decide +kernel
def t156554 : CertTree := (.conflictDup 6 8 8 11)
theorem t156554_ok : checkTreeNode 12 85 12 [3,5,0,1,0,9,10,7,11,4,2] [] [] t156554 = true := by
  decide +kernel
def t156553 : CertTree := (.advance 3 5 t185400)
theorem t156553_ok : checkTreeNode 12 85 12 [3,5,0,1,11,9,10,7,0,4,2] [] [] t156553 = true := by
  dsimp only [t156553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185400_ok]
  decide +kernel
def t156552 : CertTree := (.conflictDup 1 4 6 8)
theorem t156552_ok : checkTreeNode 12 85 12 [3,5,11,1,0,9,10,7,0,4,2] [] [] t156552 = true := by
  decide +kernel
def t156551 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156551_ok : checkTreeNode 12 85 12 [3,5,0,1,0,9,10,7,0,4,2] [11] [] t156551 = true := by
  decide +kernel
def t156550 : CertTree := (.branch false t185396 [(2,t185397),(6,t185398),(8,t185399)])
theorem t156550_ok : checkTreeNode 12 85 12 [3,5,0,1,10,9,0,7,0,4,2] [] [] t156550 = true := by
  dsimp only [t156550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185396_ok,t185397_ok,t185398_ok,t185399_ok]
  decide +kernel
def t156549 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t156549_ok : checkTreeNode 12 85 12 [3,5,0,1,9,0,0,7,11,4,2] [] [] t156549 = true := by
  decide +kernel
def t156548 : CertTree := (.branch false t185392 [(2,t185393),(5,t185394),(8,t185395)])
theorem t156548_ok : checkTreeNode 12 85 12 [3,5,0,1,9,0,11,7,0,4,2] [] [] t156548 = true := by
  dsimp only [t156548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185392_ok,t185393_ok,t185394_ok,t185395_ok]
  decide +kernel
def t156547 : CertTree := (.branch false t185388 [(2,t185389),(6,t185390),(8,t185391)])
theorem t156547_ok : checkTreeNode 12 85 12 [3,5,0,1,9,11,0,7,0,4,2] [] [] t156547 = true := by
  dsimp only [t156547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185388_ok,t185389_ok,t185390_ok,t185391_ok]
  decide +kernel
def t156546 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t156546_ok : checkTreeNode 12 85 12 [3,5,11,1,9,0,0,7,0,4,2] [] [] t156546 = true := by
  decide +kernel
def t156545 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t156545_ok : checkTreeNode 12 85 12 [3,5,0,1,9,0,0,7,0,4,2] [11] [] t156545 = true := by
  decide +kernel
def t156544 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t156544_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,7,11,9,4,2] [] [] t156544 = true := by
  decide +kernel
def t156543 : CertTree := (.advance 3 5 t185387)
theorem t156543_ok : checkTreeNode 12 85 12 [3,5,0,1,11,10,7,0,9,4,2] [] [] t156543 = true := by
  dsimp only [t156543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185387_ok]
  decide +kernel
def t156542 : CertTree := (.conflictDup 1 4 5 7)
theorem t156542_ok : checkTreeNode 12 85 12 [3,5,11,1,0,10,7,0,9,4,2] [] [] t156542 = true := by
  decide +kernel
def t156541 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156541_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,7,0,9,4,2] [11] [] t156541 = true := by
  decide +kernel
def t156540 : CertTree := (.branch false t185383 [(2,t185384),(5,t185385),(7,t185386)])
theorem t156540_ok : checkTreeNode 12 85 12 [3,5,0,1,10,0,7,0,9,4,2] [] [] t156540 = true := by
  dsimp only [t156540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185383_ok,t185384_ok,t185385_ok,t185386_ok]
  decide +kernel
def t156539 : CertTree := (.conflictDup 5 7 8 11)
theorem t156539_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,7,9,11,4,2] [] [] t156539 = true := by
  decide +kernel
def t156538 : CertTree := (.advance 3 5 t185382)
theorem t156538_ok : checkTreeNode 12 85 12 [3,5,0,1,11,10,7,9,0,4,2] [] [] t156538 = true := by
  dsimp only [t156538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185382_ok]
  decide +kernel
def t156537 : CertTree := (.conflictDup 1 3 6 8)
theorem t156537_ok : checkTreeNode 12 85 12 [3,5,11,1,0,10,7,9,0,4,2] [] [] t156537 = true := by
  decide +kernel
def t156536 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156536_ok : checkTreeNode 12 85 12 [3,5,0,1,0,10,7,9,0,4,2] [11] [] t156536 = true := by
  decide +kernel
def t156535 : CertTree := (.branch false t185378 [(2,t185379),(5,t185380),(8,t185381)])
theorem t156535_ok : checkTreeNode 12 85 12 [3,5,0,1,10,0,7,9,0,4,2] [] [] t156535 = true := by
  dsimp only [t156535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185378_ok,t185379_ok,t185380_ok,t185381_ok]
  decide +kernel
def t156534 : CertTree := (.conflictDup 6 8 8 11)
theorem t156534_ok : checkTreeNode 12 85 12 [3,5,0,1,0,9,7,10,11,4,2] [] [] t156534 = true := by
  decide +kernel
def t156533 : CertTree := (.advance 3 5 t185377)
theorem t156533_ok : checkTreeNode 12 85 12 [3,5,0,1,11,9,7,10,0,4,2] [] [] t156533 = true := by
  dsimp only [t156533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185377_ok]
  decide +kernel
def t156532 : CertTree := (.conflictDup 1 4 6 8)
theorem t156532_ok : checkTreeNode 12 85 12 [3,5,11,1,0,9,7,10,0,4,2] [] [] t156532 = true := by
  decide +kernel
def t156531 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156531_ok : checkTreeNode 12 85 12 [3,5,0,1,0,9,7,10,0,4,2] [11] [] t156531 = true := by
  decide +kernel
def t156530 : CertTree := (.branch false t185373 [(2,t185374),(7,t185375),(8,t185376)])
theorem t156530_ok : checkTreeNode 12 85 12 [3,5,0,1,10,9,7,0,0,4,2] [] [] t156530 = true := by
  dsimp only [t156530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185373_ok,t185374_ok,t185375_ok,t185376_ok]
  decide +kernel
def t156529 : CertTree := (.branch false t185369 [(2,t185370),(5,t185371),(7,t185372)])
theorem t156529_ok : checkTreeNode 12 85 12 [3,5,0,1,9,0,7,0,11,4,2] [] [] t156529 = true := by
  dsimp only [t156529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185369_ok,t185370_ok,t185371_ok,t185372_ok]
  decide +kernel
def t156528 : CertTree := (.branch false t185365 [(2,t185366),(5,t185367),(8,t185368)])
theorem t156528_ok : checkTreeNode 12 85 12 [3,5,0,1,9,0,7,11,0,4,2] [] [] t156528 = true := by
  dsimp only [t156528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185365_ok,t185366_ok,t185367_ok,t185368_ok]
  decide +kernel
def t156527 : CertTree := (.branch false t185361 [(2,t185362),(7,t185363),(8,t185364)])
theorem t156527_ok : checkTreeNode 12 85 12 [3,5,0,1,9,11,7,0,0,4,2] [] [] t156527 = true := by
  dsimp only [t156527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185361_ok,t185362_ok,t185363_ok,t185364_ok]
  decide +kernel
def t156526 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t156526_ok : checkTreeNode 12 85 12 [3,5,11,1,9,0,7,0,0,4,2] [] [] t156526 = true := by
  decide +kernel
def t156525 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t156525_ok : checkTreeNode 12 85 12 [3,5,0,1,9,0,7,0,0,4,2] [11] [] t156525 = true := by
  decide +kernel
def t156524 : CertTree := (.branch false t185358 [(2,t185359),(4,t185360)])
theorem t156524_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,11,10,9,4,2] [] [] t156524 = true := by
  dsimp only [t156524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185358_ok,t185359_ok,t185360_ok]
  decide +kernel
def t156523 : CertTree := (.conflictDup 3 6 7 9)
theorem t156523_ok : checkTreeNode 12 85 12 [3,5,0,1,11,7,0,10,9,4,2] [] [] t156523 = true := by
  decide +kernel
def t156522 : CertTree := (.conflictDup 0 3 7 9)
theorem t156522_ok : checkTreeNode 12 85 12 [3,5,11,1,0,7,0,10,9,4,2] [] [] t156522 = true := by
  decide +kernel
def t156521 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156521_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,0,10,9,4,2] [11] [] t156521 = true := by
  decide +kernel
def t156520 : CertTree := (.branch false t185355 [(2,t185356),(4,t185357)])
theorem t156520_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,10,11,9,4,2] [] [] t156520 = true := by
  dsimp only [t156520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185355_ok,t185356_ok,t185357_ok]
  decide +kernel
def t156519 : CertTree := (.advance 3 5 t185354)
theorem t156519_ok : checkTreeNode 12 85 12 [3,5,0,1,11,7,10,0,9,4,2] [] [] t156519 = true := by
  dsimp only [t156519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185354_ok]
  decide +kernel
def t156518 : CertTree := (.conflictDup 1 4 5 7)
theorem t156518_ok : checkTreeNode 12 85 12 [3,5,11,1,0,7,10,0,9,4,2] [] [] t156518 = true := by
  decide +kernel
def t156517 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156517_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,10,0,9,4,2] [11] [] t156517 = true := by
  decide +kernel
def t156516 : CertTree := (.branch false t185350 [(2,t185351),(6,t185352),(7,t185353)])
theorem t156516_ok : checkTreeNode 12 85 12 [3,5,0,1,10,7,0,0,9,4,2] [] [] t156516 = true := by
  dsimp only [t156516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185350_ok,t185351_ok,t185352_ok,t185353_ok]
  decide +kernel
def t156515 : CertTree := (.branch false t185347 [(2,t185348),(4,t185349)])
theorem t156515_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,11,9,10,4,2] [] [] t156515 = true := by
  dsimp only [t156515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185347_ok,t185348_ok,t185349_ok]
  decide +kernel
def t156514 : CertTree := (.conflictDup 3 6 7 9)
theorem t156514_ok : checkTreeNode 12 85 12 [3,5,0,1,11,7,0,9,10,4,2] [] [] t156514 = true := by
  decide +kernel
def t156513 : CertTree := (.conflictDup 1 3 8 11)
theorem t156513_ok : checkTreeNode 12 85 12 [3,5,11,1,0,7,0,9,10,4,2] [] [] t156513 = true := by
  decide +kernel
def t156512 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156512_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,0,9,10,4,2] [11] [] t156512 = true := by
  decide +kernel
def t156511 : CertTree := (.conflictDup 5 7 8 11)
theorem t156511_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,10,9,11,4,2] [] [] t156511 = true := by
  decide +kernel
def t156510 : CertTree := (.conflictDup 3 6 6 8)
theorem t156510_ok : checkTreeNode 12 85 12 [3,5,0,1,11,7,10,9,0,4,2] [] [] t156510 = true := by
  decide +kernel
def t156509 : CertTree := (.conflictDup 0 3 6 8)
theorem t156509_ok : checkTreeNode 12 85 12 [3,5,11,1,0,7,10,9,0,4,2] [] [] t156509 = true := by
  decide +kernel
def t156508 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156508_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,10,9,0,4,2] [11] [] t156508 = true := by
  decide +kernel
def t156507 : CertTree := (.branch false t185343 [(2,t185344),(6,t185345),(8,t185346)])
theorem t156507_ok : checkTreeNode 12 85 12 [3,5,0,1,10,7,0,9,0,4,2] [] [] t156507 = true := by
  dsimp only [t156507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185343_ok,t185344_ok,t185345_ok,t185346_ok]
  decide +kernel
def t156506 : CertTree := (.branch false t185340 [(2,t185341),(4,t185342)])
theorem t156506_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,9,10,11,4,2] [] [] t156506 = true := by
  dsimp only [t156506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185340_ok,t185341_ok,t185342_ok]
  decide +kernel
def t156505 : CertTree := (.conflictDup 3 6 6 8)
theorem t156505_ok : checkTreeNode 12 85 12 [3,5,0,1,11,7,9,10,0,4,2] [] [] t156505 = true := by
  decide +kernel
def t156504 : CertTree := (.conflictDup 0 3 6 8)
theorem t156504_ok : checkTreeNode 12 85 12 [3,5,11,1,0,7,9,10,0,4,2] [] [] t156504 = true := by
  decide +kernel
def t156503 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156503_ok : checkTreeNode 12 85 12 [3,5,0,1,0,7,9,10,0,4,2] [11] [] t156503 = true := by
  decide +kernel
def t156502 : CertTree := (.branch false t185336 [(2,t185337),(7,t185338),(8,t185339)])
theorem t156502_ok : checkTreeNode 12 85 12 [3,5,0,1,10,7,9,0,0,4,2] [] [] t156502 = true := by
  dsimp only [t156502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185336_ok,t185337_ok,t185338_ok,t185339_ok]
  decide +kernel
def t156501 : CertTree := (.conflictDup 3 6 8 11)
theorem t156501_ok : checkTreeNode 12 85 12 [3,5,0,1,9,7,0,0,11,4,2] [] [] t156501 = true := by
  decide +kernel
def t156500 : CertTree := (.branch false t185332 [(2,t185333),(6,t185334),(8,t185335)])
theorem t156500_ok : checkTreeNode 12 85 12 [3,5,0,1,9,7,0,11,0,4,2] [] [] t156500 = true := by
  dsimp only [t156500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185332_ok,t185333_ok,t185334_ok,t185335_ok]
  decide +kernel
def t156499 : CertTree := (.branch false t185328 [(2,t185329),(7,t185330),(8,t185331)])
theorem t156499_ok : checkTreeNode 12 85 12 [3,5,0,1,9,7,11,0,0,4,2] [] [] t156499 = true := by
  dsimp only [t156499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185328_ok,t185329_ok,t185330_ok,t185331_ok]
  decide +kernel
def t156498 : CertTree := (.conflictDup 1 3 4 6)
theorem t156498_ok : checkTreeNode 12 85 12 [3,5,11,1,9,7,0,0,0,4,2] [] [] t156498 = true := by
  decide +kernel
def t156497 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t156497_ok : checkTreeNode 12 85 12 [3,5,0,1,9,7,0,0,0,4,2] [11] [] t156497 = true := by
  decide +kernel
def t116569 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t116569_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,9,10,7,4,2] [] [] t116569 = true := by
  decide +kernel
def t116568 : CertTree := (.advance 8 10 t156565)
theorem t116568_ok : checkTreeNode 12 85 11 [3,5,0,1,0,10,9,0,7,4,2] [] [] t116568 = true := by
  dsimp only [t116568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156565_ok]
  decide +kernel
def t116567 : CertTree := (.conflictDup 3 5 8 10)
theorem t116567_ok : checkTreeNode 12 85 11 [3,5,0,1,10,0,9,0,7,4,2] [] [] t116567 = true := by
  decide +kernel
def t116566 : CertTree := (.conflictDup 2 4 8 10)
theorem t116566_ok : checkTreeNode 12 85 11 [3,5,10,1,0,0,9,0,7,4,2] [] [] t116566 = true := by
  decide +kernel
def t116565 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116565_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,9,0,7,4,2] [10] [] t116565 = true := by
  decide +kernel
def t116564 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t116564_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,0,10,7,4,2] [] [] t116564 = true := by
  decide +kernel
def t116563 : CertTree := (.advance 8 10 t156564)
theorem t116563_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,10,0,7,4,2] [] [] t116563 = true := by
  dsimp only [t116563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156564_ok]
  decide +kernel
def t116562 : CertTree := (.conflictDup 3 5 8 10)
theorem t116562_ok : checkTreeNode 12 85 11 [3,5,0,1,10,9,0,0,7,4,2] [] [] t116562 = true := by
  decide +kernel
def t116561 : CertTree := (.conflictDup 2 4 8 10)
theorem t116561_ok : checkTreeNode 12 85 11 [3,5,10,1,0,9,0,0,7,4,2] [] [] t116561 = true := by
  decide +kernel
def t116560 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116560_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,0,0,7,4,2] [10] [] t116560 = true := by
  decide +kernel
def t116559 : CertTree := (.conflictDup 6 8 8 11)
theorem t116559_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,9,7,10,4,2] [] [] t116559 = true := by
  decide +kernel
def t116558 : CertTree := (.branch false t156560 [(2,t156561),(4,t156562),(8,t156563)])
theorem t116558_ok : checkTreeNode 12 85 11 [3,5,0,1,0,10,9,7,0,4,2] [] [] t116558 = true := by
  dsimp only [t116558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156560_ok,t156561_ok,t156562_ok,t156563_ok]
  decide +kernel
def t116557 : CertTree := (.advance 3 5 t156559)
theorem t116557_ok : checkTreeNode 12 85 11 [3,5,0,1,10,0,9,7,0,4,2] [] [] t116557 = true := by
  dsimp only [t116557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156559_ok]
  decide +kernel
def t116556 : CertTree := (.conflictDup 1 4 6 8)
theorem t116556_ok : checkTreeNode 12 85 11 [3,5,10,1,0,0,9,7,0,4,2] [] [] t116556 = true := by
  decide +kernel
def t116555 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116555_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,9,7,0,4,2] [10] [] t116555 = true := by
  decide +kernel
def t116554 : CertTree := (.branch false t156555 [(2,t156556),(4,t156557),(6,t156558)])
theorem t116554_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,0,7,10,4,2] [] [] t116554 = true := by
  dsimp only [t116554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156555_ok,t156556_ok,t156557_ok,t156558_ok]
  decide +kernel
def t116553 : CertTree := (.branch false t156551 [(2,t156552),(4,t156553),(8,t156554)])
theorem t116553_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,10,7,0,4,2] [] [] t116553 = true := by
  dsimp only [t116553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156551_ok,t156552_ok,t156553_ok,t156554_ok]
  decide +kernel
def t116552 : CertTree := (.advance 3 5 t156550)
theorem t116552_ok : checkTreeNode 12 85 11 [3,5,0,1,10,9,0,7,0,4,2] [] [] t116552 = true := by
  dsimp only [t116552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156550_ok]
  decide +kernel
def t116551 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116551_ok : checkTreeNode 12 85 11 [3,5,10,1,0,9,0,7,0,4,2] [] [] t116551 = true := by
  decide +kernel
def t116550 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116550_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,0,7,0,4,2] [10] [] t116550 = true := by
  decide +kernel
def t116549 : CertTree := (.branch false t156545 [(2,t156546),(5,t156547),(6,t156548),(8,t156549)])
theorem t116549_ok : checkTreeNode 12 85 11 [3,5,0,1,9,0,0,7,0,4,2] [] [] t116549 = true := by
  dsimp only [t116549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156545_ok,t156546_ok,t156547_ok,t156548_ok,t156549_ok]
  decide +kernel
def t116548 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t116548_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,7,10,9,4,2] [] [] t116548 = true := by
  decide +kernel
def t116547 : CertTree := (.branch false t156541 [(2,t156542),(4,t156543),(7,t156544)])
theorem t116547_ok : checkTreeNode 12 85 11 [3,5,0,1,0,10,7,0,9,4,2] [] [] t116547 = true := by
  dsimp only [t116547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156541_ok,t156542_ok,t156543_ok,t156544_ok]
  decide +kernel
def t116546 : CertTree := (.advance 3 5 t156540)
theorem t116546_ok : checkTreeNode 12 85 11 [3,5,0,1,10,0,7,0,9,4,2] [] [] t116546 = true := by
  dsimp only [t116546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156540_ok]
  decide +kernel
def t116545 : CertTree := (.conflictDup 1 3 8 11)
theorem t116545_ok : checkTreeNode 12 85 11 [3,5,10,1,0,0,7,0,9,4,2] [] [] t116545 = true := by
  decide +kernel
def t116544 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116544_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,7,0,9,4,2] [10] [] t116544 = true := by
  decide +kernel
def t116543 : CertTree := (.conflictDup 6 8 8 11)
theorem t116543_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,7,9,10,4,2] [] [] t116543 = true := by
  decide +kernel
def t116542 : CertTree := (.branch false t156536 [(2,t156537),(4,t156538),(8,t156539)])
theorem t116542_ok : checkTreeNode 12 85 11 [3,5,0,1,0,10,7,9,0,4,2] [] [] t116542 = true := by
  dsimp only [t116542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156536_ok,t156537_ok,t156538_ok,t156539_ok]
  decide +kernel
def t116541 : CertTree := (.advance 3 5 t156535)
theorem t116541_ok : checkTreeNode 12 85 11 [3,5,0,1,10,0,7,9,0,4,2] [] [] t116541 = true := by
  dsimp only [t116541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156535_ok]
  decide +kernel
def t116540 : CertTree := (.conflictDup 1 4 6 8)
theorem t116540_ok : checkTreeNode 12 85 11 [3,5,10,1,0,0,7,9,0,4,2] [] [] t116540 = true := by
  decide +kernel
def t116539 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116539_ok : checkTreeNode 12 85 11 [3,5,0,1,0,0,7,9,0,4,2] [10] [] t116539 = true := by
  decide +kernel
def t116538 : CertTree := (.conflictDup 5 7 8 11)
theorem t116538_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,7,0,10,4,2] [] [] t116538 = true := by
  decide +kernel
def t116537 : CertTree := (.branch false t156531 [(2,t156532),(4,t156533),(8,t156534)])
theorem t116537_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,7,10,0,4,2] [] [] t116537 = true := by
  dsimp only [t116537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156531_ok,t156532_ok,t156533_ok,t156534_ok]
  decide +kernel
def t116536 : CertTree := (.advance 3 5 t156530)
theorem t116536_ok : checkTreeNode 12 85 11 [3,5,0,1,10,9,7,0,0,4,2] [] [] t116536 = true := by
  dsimp only [t116536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156530_ok]
  decide +kernel
def t116535 : CertTree := (.conflictDup 1 4 5 7)
theorem t116535_ok : checkTreeNode 12 85 11 [3,5,10,1,0,9,7,0,0,4,2] [] [] t116535 = true := by
  decide +kernel
def t116534 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116534_ok : checkTreeNode 12 85 11 [3,5,0,1,0,9,7,0,0,4,2] [10] [] t116534 = true := by
  decide +kernel
def t116533 : CertTree := (.branch false t156525 [(2,t156526),(5,t156527),(7,t156528),(8,t156529)])
theorem t116533_ok : checkTreeNode 12 85 11 [3,5,0,1,9,0,7,0,0,4,2] [] [] t116533 = true := by
  dsimp only [t116533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156525_ok,t156526_ok,t156527_ok,t156528_ok,t156529_ok]
  decide +kernel
def t116532 : CertTree := (.branch false t156521 [(2,t156522),(4,t156523),(6,t156524)])
theorem t116532_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,10,9,4,2] [] [] t116532 = true := by
  dsimp only [t116532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156521_ok,t156522_ok,t156523_ok,t156524_ok]
  decide +kernel
def t116531 : CertTree := (.branch false t156517 [(2,t156518),(4,t156519),(7,t156520)])
theorem t116531_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,10,0,9,4,2] [] [] t116531 = true := by
  dsimp only [t116531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156517_ok,t156518_ok,t156519_ok,t156520_ok]
  decide +kernel
def t116530 : CertTree := (.advance 3 5 t156516)
theorem t116530_ok : checkTreeNode 12 85 11 [3,5,0,1,10,7,0,0,9,4,2] [] [] t116530 = true := by
  dsimp only [t116530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156516_ok]
  decide +kernel
def t116529 : CertTree := (.conflictDup 1 3 8 11)
theorem t116529_ok : checkTreeNode 12 85 11 [3,5,10,1,0,7,0,0,9,4,2] [] [] t116529 = true := by
  decide +kernel
def t116528 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116528_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,0,9,4,2] [10] [] t116528 = true := by
  decide +kernel
def t116527 : CertTree := (.branch false t156512 [(2,t156513),(4,t156514),(6,t156515)])
theorem t116527_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,9,10,4,2] [] [] t116527 = true := by
  dsimp only [t116527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156512_ok,t156513_ok,t156514_ok,t156515_ok]
  decide +kernel
def t116526 : CertTree := (.branch false t156508 [(2,t156509),(4,t156510),(8,t156511)])
theorem t116526_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,10,9,0,4,2] [] [] t116526 = true := by
  dsimp only [t116526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156508_ok,t156509_ok,t156510_ok,t156511_ok]
  decide +kernel
def t116525 : CertTree := (.advance 3 5 t156507)
theorem t116525_ok : checkTreeNode 12 85 11 [3,5,0,1,10,7,0,9,0,4,2] [] [] t116525 = true := by
  dsimp only [t116525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156507_ok]
  decide +kernel
def t116524 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116524_ok : checkTreeNode 12 85 11 [3,5,10,1,0,7,0,9,0,4,2] [] [] t116524 = true := by
  decide +kernel
def t116523 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116523_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,0,9,0,4,2] [10] [] t116523 = true := by
  decide +kernel
def t116522 : CertTree := (.conflictDup 5 7 8 11)
theorem t116522_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,9,0,10,4,2] [] [] t116522 = true := by
  decide +kernel
def t116521 : CertTree := (.branch false t156503 [(2,t156504),(4,t156505),(8,t156506)])
theorem t116521_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,9,10,0,4,2] [] [] t116521 = true := by
  dsimp only [t116521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156503_ok,t156504_ok,t156505_ok,t156506_ok]
  decide +kernel
def t116520 : CertTree := (.advance 3 5 t156502)
theorem t116520_ok : checkTreeNode 12 85 11 [3,5,0,1,10,7,9,0,0,4,2] [] [] t116520 = true := by
  dsimp only [t116520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156502_ok]
  decide +kernel
def t116519 : CertTree := (.conflictDup 1 4 5 7)
theorem t116519_ok : checkTreeNode 12 85 11 [3,5,10,1,0,7,9,0,0,4,2] [] [] t116519 = true := by
  decide +kernel
def t116518 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116518_ok : checkTreeNode 12 85 11 [3,5,0,1,0,7,9,0,0,4,2] [10] [] t116518 = true := by
  decide +kernel
def t116517 : CertTree := (.branch false t156497 [(2,t156498),(6,t156499),(7,t156500),(8,t156501)])
theorem t116517_ok : checkTreeNode 12 85 11 [3,5,0,1,9,7,0,0,0,4,2] [] [] t116517 = true := by
  dsimp only [t116517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156497_ok,t156498_ok,t156499_ok,t156500_ok,t156501_ok]
  decide +kernel
def t77383 : CertTree := (.dual 10003 [(1429,p 0x2a79a31482c418820c2),(2857,p 0x79a294a)] [])
theorem t77383_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,0,9,7,4,2] [] [] t77383 = true := by
  decide +kernel
def t77382 : CertTree := (.branch false t116565 [(2,t116566),(4,t116567),(5,t116568),(7,t116569)])
theorem t77382_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,9,0,7,4,2] [] [] t77382 = true := by
  dsimp only [t77382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116565_ok,t116566_ok,t116567_ok,t116568_ok,t116569_ok]
  decide +kernel
def t77381 : CertTree := (.branch false t116560 [(2,t116561),(4,t116562),(6,t116563),(7,t116564)])
theorem t77381_ok : checkTreeNode 12 85 10 [3,5,0,1,0,9,0,0,7,4,2] [] [] t77381 = true := by
  dsimp only [t77381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116560_ok,t116561_ok,t116562_ok,t116563_ok,t116564_ok]
  decide +kernel
def t77380 : CertTree := (.dual 10000 [(3333,p 0x44f18c61218c4),(6667,p 0x89e318c)] [])
theorem t77380_ok : checkTreeNode 12 85 10 [3,5,0,1,9,0,0,0,7,4,2] [] [] t77380 = true := by
  decide +kernel
def t77379 : CertTree := (.dual 48 [(2,p 0x5d74d11ca40c51852882942),(1,p 0x174d13c62902946),(2,p 0xba289e3148),(3,p 0x8a279a2948),(1,p 0x2279a294a)] [])
theorem t77379_ok : checkTreeNode 12 85 10 [3,5,9,1,0,0,0,0,7,4,2] [] [] t77379 = true := by
  decide +kernel
def t77378 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t77378_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,0,0,7,4,2] [9] [] t77378 = true := by
  decide +kernel
def t77377 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t77377_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,0,7,9,4,2] [] [] t77377 = true := by
  decide +kernel
def t77376 : CertTree := (.branch false t116555 [(2,t116556),(4,t116557),(5,t116558),(8,t116559)])
theorem t77376_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,9,7,0,4,2] [] [] t77376 = true := by
  dsimp only [t77376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116555_ok,t116556_ok,t116557_ok,t116558_ok,t116559_ok]
  decide +kernel
def t77375 : CertTree := (.branch false t116550 [(2,t116551),(4,t116552),(6,t116553),(8,t116554)])
theorem t77375_ok : checkTreeNode 12 85 10 [3,5,0,1,0,9,0,7,0,4,2] [] [] t77375 = true := by
  dsimp only [t77375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116550_ok,t116551_ok,t116552_ok,t116553_ok,t116554_ok]
  decide +kernel
def t77374 : CertTree := (.advance 3 5 t116549)
theorem t77374_ok : checkTreeNode 12 85 10 [3,5,0,1,9,0,0,7,0,4,2] [] [] t77374 = true := by
  dsimp only [t77374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116549_ok]
  decide +kernel
def t77373 : CertTree := (.dual 4 [(1,p 0x172528226962948),(2,p 0x79a294a)] [])
theorem t77373_ok : checkTreeNode 12 85 10 [3,5,9,1,0,0,0,7,0,4,2] [] [] t77373 = true := by
  decide +kernel
def t77372 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t77372_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,0,7,0,4,2] [9] [] t77372 = true := by
  decide +kernel
def t77371 : CertTree := (.branch false t116544 [(2,t116545),(4,t116546),(5,t116547),(7,t116548)])
theorem t77371_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,7,0,9,4,2] [] [] t77371 = true := by
  dsimp only [t77371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116544_ok,t116545_ok,t116546_ok,t116547_ok,t116548_ok]
  decide +kernel
def t77370 : CertTree := (.branch false t116539 [(2,t116540),(4,t116541),(5,t116542),(8,t116543)])
theorem t77370_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,7,9,0,4,2] [] [] t77370 = true := by
  dsimp only [t77370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116539_ok,t116540_ok,t116541_ok,t116542_ok,t116543_ok]
  decide +kernel
def t77369 : CertTree := (.branch false t116534 [(2,t116535),(4,t116536),(7,t116537),(8,t116538)])
theorem t77369_ok : checkTreeNode 12 85 10 [3,5,0,1,0,9,7,0,0,4,2] [] [] t77369 = true := by
  dsimp only [t77369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116534_ok,t116535_ok,t116536_ok,t116537_ok,t116538_ok]
  decide +kernel
def t77368 : CertTree := (.advance 3 5 t116533)
theorem t77368_ok : checkTreeNode 12 85 10 [3,5,0,1,9,0,7,0,0,4,2] [] [] t77368 = true := by
  dsimp only [t77368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116533_ok]
  decide +kernel
def t77367 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t77367_ok : checkTreeNode 12 85 10 [3,5,9,1,0,0,7,0,0,4,2] [] [] t77367 = true := by
  decide +kernel
def t77366 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77366_ok : checkTreeNode 12 85 10 [3,5,0,1,0,0,7,0,0,4,2] [9] [] t77366 = true := by
  decide +kernel
def t77365 : CertTree := (.branch false t116528 [(2,t116529),(4,t116530),(6,t116531),(7,t116532)])
theorem t77365_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,0,0,9,4,2] [] [] t77365 = true := by
  dsimp only [t77365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116528_ok,t116529_ok,t116530_ok,t116531_ok,t116532_ok]
  decide +kernel
def t77364 : CertTree := (.branch false t116523 [(2,t116524),(4,t116525),(6,t116526),(8,t116527)])
theorem t77364_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,0,9,0,4,2] [] [] t77364 = true := by
  dsimp only [t77364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116523_ok,t116524_ok,t116525_ok,t116526_ok,t116527_ok]
  decide +kernel
def t77363 : CertTree := (.branch false t116518 [(2,t116519),(4,t116520),(7,t116521),(8,t116522)])
theorem t77363_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,9,0,0,4,2] [] [] t77363 = true := by
  dsimp only [t77363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116518_ok,t116519_ok,t116520_ok,t116521_ok,t116522_ok]
  decide +kernel
def t77362 : CertTree := (.advance 3 5 t116517)
theorem t77362_ok : checkTreeNode 12 85 10 [3,5,0,1,9,7,0,0,0,4,2] [] [] t77362 = true := by
  dsimp only [t77362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116517_ok]
  decide +kernel
def t77361 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t77361_ok : checkTreeNode 12 85 10 [3,5,9,1,0,7,0,0,0,4,2] [] [] t77361 = true := by
  decide +kernel
def t77360 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77360_ok : checkTreeNode 12 85 10 [3,5,0,1,0,7,0,0,0,4,2] [9] [] t77360 = true := by
  decide +kernel
def t41900 : CertTree := (.branch false t77378 [(2,t77379),(4,t77380),(5,t77381),(6,t77382),(7,t77383)])
theorem t41900_ok : checkTreeNode 12 85 9 [3,5,0,1,0,0,0,0,7,4,2] [] [] t41900 = true := by
  dsimp only [t41900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77378_ok,t77379_ok,t77380_ok,t77381_ok,t77382_ok,t77383_ok]
  decide +kernel
def t41899 : CertTree := (.branch false t77372 [(2,t77373),(4,t77374),(5,t77375),(6,t77376),(8,t77377)])
theorem t41899_ok : checkTreeNode 12 85 9 [3,5,0,1,0,0,0,7,0,4,2] [] [] t41899 = true := by
  dsimp only [t41899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77372_ok,t77373_ok,t77374_ok,t77375_ok,t77376_ok,t77377_ok]
  decide +kernel
def t41898 : CertTree := (.branch false t77366 [(2,t77367),(4,t77368),(5,t77369),(7,t77370),(8,t77371)])
theorem t41898_ok : checkTreeNode 12 85 9 [3,5,0,1,0,0,7,0,0,4,2] [] [] t41898 = true := by
  dsimp only [t41898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77366_ok,t77367_ok,t77368_ok,t77369_ok,t77370_ok,t77371_ok]
  decide +kernel
def t41897 : CertTree := (.branch false t77360 [(2,t77361),(4,t77362),(6,t77363),(7,t77364),(8,t77365)])
theorem t41897_ok : checkTreeNode 12 85 9 [3,5,0,1,0,7,0,0,0,4,2] [] [] t41897 = true := by
  dsimp only [t41897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77360_ok,t77361_ok,t77362_ok,t77363_ok,t77364_ok,t77365_ok]
  decide +kernel
def t20824 : CertTree := (.advance 0 2 t41900)
theorem t20824_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,0,0,7,4,2] [] [] t20824 = true := by
  dsimp only [t20824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41900_ok]
  decide +kernel
def t20823 : CertTree := (.advance 0 2 t41899)
theorem t20823_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,0,7,0,4,2] [] [] t20823 = true := by
  dsimp only [t20823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41899_ok]
  decide +kernel
def t20822 : CertTree := (.advance 0 2 t41898)
theorem t20822_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,7,0,0,4,2] [] [] t20822 = true := by
  dsimp only [t20822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41898_ok]
  decide +kernel
def t20821 : CertTree := (.advance 0 2 t41897)
theorem t20821_ok : checkTreeNode 12 85 8 [3,5,0,1,0,7,0,0,0,4,2] [] [] t20821 = true := by
  dsimp only [t20821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41897_ok]
  decide +kernel
def t20820 : CertTree := (.conflictDup 0 2 3 5)
theorem t20820_ok : checkTreeNode 12 85 8 [3,5,0,1,7,0,0,0,0,4,2] [] [] t20820 = true := by
  decide +kernel
def t20819 : CertTree := (.conflictDup 0 2 2 4)
theorem t20819_ok : checkTreeNode 12 85 8 [3,5,7,1,0,0,0,0,0,4,2] [] [] t20819 = true := by
  decide +kernel
def t20818 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20818_ok : checkTreeNode 12 85 8 [3,5,0,1,0,0,0,0,0,4,2] [7] [] t20818 = true := by
  decide +kernel
def t9788 : CertTree := (.branch false t20818 [(2,t20819),(4,t20820),(5,t20821),(6,t20822),(7,t20823),(8,t20824)])
theorem t9788_ok : checkTreeNode 12 85 7 [3,5,0,1,0,0,0,0,0,4,2] [] [] t9788 = true := by
  dsimp only [t9788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20818_ok,t20819_ok,t20820_ok,t20821_ok,t20822_ok,t20823_ok,t20824_ok]
  decide +kernel
def t3908 : CertTree := (.conflictDup 3 5 9 11)
theorem t3908_ok : checkTreeNode 12 85 6 [3,0,0,1,5,0,0,0,0,4,2] [] [] t3908 = true := by
  decide +kernel
def t3907 : CertTree := (.conflictDup 2 4 9 11)
theorem t3907_ok : checkTreeNode 12 85 6 [3,0,5,1,0,0,0,0,0,4,2] [] [] t3907 = true := by
  decide +kernel
def t3906 : CertTree := (.advance 9 11 t9788)
theorem t3906_ok : checkTreeNode 12 85 6 [3,5,0,1,0,0,0,0,0,4,2] [] [] t3906 = true := by
  dsimp only [t3906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9788_ok]
  decide +kernel
end Pure12L85
