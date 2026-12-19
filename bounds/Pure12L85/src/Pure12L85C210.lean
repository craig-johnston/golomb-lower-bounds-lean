import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208608 : CertTree := (.conflictDup 3 6 7 11)
theorem t208608_ok : checkTreeNode 12 85 16 [1,8,0,5,11,12,2,15,6,4,3] [] [] t208608 = true := by
  decide +kernel
def t208607 : CertTree := (.conflictDup 1 3 4 6)
theorem t208607_ok : checkTreeNode 12 85 16 [1,8,15,5,11,12,2,0,6,4,3] [] [] t208607 = true := by
  decide +kernel
def t208606 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208606_ok : checkTreeNode 12 85 16 [1,8,0,5,11,12,2,0,6,4,3] [15] [] t208606 = true := by
  decide +kernel
def t208605 : CertTree := (.conflictDup 0 4 7 10)
theorem t208605_ok : checkTreeNode 12 85 16 [1,8,11,5,0,12,2,15,6,4,3] [] [] t208605 = true := by
  decide +kernel
def t208604 : CertTree := (.conflictDup 0 3 3 5)
theorem t208604_ok : checkTreeNode 12 85 16 [1,8,11,5,15,12,2,0,6,4,3] [] [] t208604 = true := by
  decide +kernel
def t208603 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208603_ok : checkTreeNode 12 85 16 [1,8,11,5,0,12,2,0,6,4,3] [15] [] t208603 = true := by
  decide +kernel
def t202837 : CertTree := (.branch false t208606 [(2,t208607),(7,t208608)])
theorem t202837_ok : checkTreeNode 12 85 15 [1,8,0,5,11,12,2,0,6,4,3] [] [] t202837 = true := by
  dsimp only [t202837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208606_ok,t208607_ok,t208608_ok]
  decide +kernel
def t202836 : CertTree := (.conflictDup 1 3 7 9)
theorem t202836_ok : checkTreeNode 12 85 15 [1,8,12,5,11,0,2,14,6,4,3] [] [] t202836 = true := by
  decide +kernel
def t202835 : CertTree := (.conflictDup 3 5 5 7)
theorem t202835_ok : checkTreeNode 12 85 15 [1,8,12,5,11,14,2,0,6,4,3] [] [] t202835 = true := by
  decide +kernel
def t202834 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202834_ok : checkTreeNode 12 85 15 [1,8,12,5,11,0,2,0,6,4,3] [14] [] t202834 = true := by
  decide +kernel
def t202833 : CertTree := (.branch false t208603 [(4,t208604),(7,t208605)])
theorem t202833_ok : checkTreeNode 12 85 15 [1,8,11,5,0,12,2,0,6,4,3] [] [] t202833 = true := by
  dsimp only [t202833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208603_ok,t208604_ok,t208605_ok]
  decide +kernel
def t202832 : CertTree := (.conflictDup 1 4 7 10)
theorem t202832_ok : checkTreeNode 12 85 15 [1,8,11,5,12,0,2,14,6,4,3] [] [] t202832 = true := by
  decide +kernel
def t202831 : CertTree := (.conflictDup 2 4 5 7)
theorem t202831_ok : checkTreeNode 12 85 15 [1,8,11,5,12,14,2,0,6,4,3] [] [] t202831 = true := by
  decide +kernel
def t202830 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202830_ok : checkTreeNode 12 85 15 [1,8,11,5,12,0,2,0,6,4,3] [14] [] t202830 = true := by
  decide +kernel
def t202829 : CertTree := (.conflictDup 6 8 8 11)
theorem t202829_ok : checkTreeNode 12 85 15 [1,11,10,5,0,6,2,14,9,4,3] [] [] t202829 = true := by
  decide +kernel
def t202828 : CertTree := (.conflictDup 0 3 4 7)
theorem t202828_ok : checkTreeNode 12 85 15 [1,11,10,5,14,6,2,0,9,4,3] [] [] t202828 = true := by
  decide +kernel
def t202827 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202827_ok : checkTreeNode 12 85 15 [1,11,10,5,0,6,2,0,9,4,3] [14] [] t202827 = true := by
  decide +kernel
def t202826 : CertTree := (.conflictDup 6 8 8 11)
theorem t202826_ok : checkTreeNode 12 85 15 [1,10,0,5,12,6,2,14,9,4,3] [] [] t202826 = true := by
  decide +kernel
def t202825 : CertTree := (.conflictDup 0 3 3 7)
theorem t202825_ok : checkTreeNode 12 85 15 [1,10,14,5,12,6,2,0,9,4,3] [] [] t202825 = true := by
  decide +kernel
def t202824 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202824_ok : checkTreeNode 12 85 15 [1,10,0,5,12,6,2,0,9,4,3] [14] [] t202824 = true := by
  decide +kernel
def t202823 : CertTree := (.conflictDup 6 8 8 11)
theorem t202823_ok : checkTreeNode 12 85 15 [1,10,12,5,0,6,2,14,9,4,3] [] [] t202823 = true := by
  decide +kernel
def t202822 : CertTree := (.conflictDup 1 3 4 7)
theorem t202822_ok : checkTreeNode 12 85 15 [1,10,12,5,14,6,2,0,9,4,3] [] [] t202822 = true := by
  decide +kernel
def t202821 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202821_ok : checkTreeNode 12 85 15 [1,10,12,5,0,6,2,0,9,4,3] [14] [] t202821 = true := by
  decide +kernel
def t202820 : CertTree := (.conflictDup 1 3 7 9)
theorem t202820_ok : checkTreeNode 12 85 15 [1,9,13,5,6,0,2,14,8,4,3] [] [] t202820 = true := by
  decide +kernel
def t202819 : CertTree := (.conflictDup 1 3 4 7)
theorem t202819_ok : checkTreeNode 12 85 15 [1,9,13,5,6,14,2,0,8,4,3] [] [] t202819 = true := by
  decide +kernel
def t202818 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202818_ok : checkTreeNode 12 85 15 [1,9,13,5,6,0,2,0,8,4,3] [14] [] t202818 = true := by
  decide +kernel
def t202817 : CertTree := (.conflictDup 4 6 6 8)
theorem t202817_ok : checkTreeNode 12 85 15 [1,8,0,5,6,10,2,14,13,4,3] [] [] t202817 = true := by
  decide +kernel
def t202816 : CertTree := (.conflictDup 0 3 3 7)
theorem t202816_ok : checkTreeNode 12 85 15 [1,8,14,5,6,10,2,0,13,4,3] [] [] t202816 = true := by
  decide +kernel
def t202815 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202815_ok : checkTreeNode 12 85 15 [1,8,0,5,6,10,2,0,13,4,3] [14] [] t202815 = true := by
  decide +kernel
def t189544 : CertTree := (.advance 5 7 t202837)
theorem t189544_ok : checkTreeNode 12 85 14 [1,8,0,5,11,12,2,0,6,4,3] [] [] t189544 = true := by
  dsimp only [t189544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202837_ok]
  decide +kernel
def t189543 : CertTree := (.branch false t202834 [(5,t202835),(7,t202836)])
theorem t189543_ok : checkTreeNode 12 85 14 [1,8,12,5,11,0,2,0,6,4,3] [] [] t189543 = true := by
  dsimp only [t189543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202834_ok,t202835_ok,t202836_ok]
  decide +kernel
def t189542 : CertTree := (.advance 5 7 t202833)
theorem t189542_ok : checkTreeNode 12 85 14 [1,8,11,5,0,12,2,0,6,4,3] [] [] t189542 = true := by
  dsimp only [t189542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202833_ok]
  decide +kernel
def t189541 : CertTree := (.branch false t202830 [(5,t202831),(7,t202832)])
theorem t189541_ok : checkTreeNode 12 85 14 [1,8,11,5,12,0,2,0,6,4,3] [] [] t189541 = true := by
  dsimp only [t189541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202830_ok,t202831_ok,t202832_ok]
  decide +kernel
def t189540 : CertTree := (.branch false t202827 [(4,t202828),(7,t202829)])
theorem t189540_ok : checkTreeNode 12 85 14 [1,11,10,5,0,6,2,0,9,4,3] [] [] t189540 = true := by
  dsimp only [t189540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202827_ok,t202828_ok,t202829_ok]
  decide +kernel
def t189539 : CertTree := (.branch false t202824 [(2,t202825),(7,t202826)])
theorem t189539_ok : checkTreeNode 12 85 14 [1,10,0,5,12,6,2,0,9,4,3] [] [] t189539 = true := by
  dsimp only [t189539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202824_ok,t202825_ok,t202826_ok]
  decide +kernel
def t189538 : CertTree := (.branch false t202821 [(4,t202822),(7,t202823)])
theorem t189538_ok : checkTreeNode 12 85 14 [1,10,12,5,0,6,2,0,9,4,3] [] [] t189538 = true := by
  dsimp only [t189538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202821_ok,t202822_ok,t202823_ok]
  decide +kernel
def t189537 : CertTree := (.conflictDup 6 8 8 10)
theorem t189537_ok : checkTreeNode 12 85 14 [1,9,12,5,0,6,2,13,11,4,3] [] [] t189537 = true := by
  decide +kernel
def t189536 : CertTree := (.conflictDup 3 5 8 11)
theorem t189536_ok : checkTreeNode 12 85 14 [1,9,12,5,13,6,2,0,11,4,3] [] [] t189536 = true := by
  decide +kernel
def t189535 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189535_ok : checkTreeNode 12 85 14 [1,9,12,5,0,6,2,0,11,4,3] [13] [] t189535 = true := by
  decide +kernel
def t189534 : CertTree := (.conflictDup 6 8 8 11)
theorem t189534_ok : checkTreeNode 12 85 14 [1,9,0,5,6,0,2,13,8,4,3] [] [] t189534 = true := by
  decide +kernel
def t189533 : CertTree := (.conflictDup 5 7 8 11)
theorem t189533_ok : checkTreeNode 12 85 14 [1,9,0,5,6,13,2,0,8,4,3] [] [] t189533 = true := by
  decide +kernel
def t189532 : CertTree := (.branch false t202818 [(5,t202819),(7,t202820)])
theorem t189532_ok : checkTreeNode 12 85 14 [1,9,13,5,6,0,2,0,8,4,3] [] [] t189532 = true := by
  dsimp only [t189532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202818_ok,t202819_ok,t202820_ok]
  decide +kernel
def t189531 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t189531_ok : checkTreeNode 12 85 14 [1,9,0,5,6,0,2,0,8,4,3] [13] [] t189531 = true := by
  decide +kernel
def t189530 : CertTree := (.branch false t202815 [(2,t202816),(7,t202817)])
theorem t189530_ok : checkTreeNode 12 85 14 [1,8,0,5,6,10,2,0,13,4,3] [] [] t189530 = true := by
  dsimp only [t189530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202815_ok,t202816_ok,t202817_ok]
  decide +kernel
def t189529 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t189529_ok : checkTreeNode 12 85 14 [1,8,0,5,6,10,2,13,0,4,3] [] [] t189529 = true := by
  decide +kernel
def t189528 : CertTree := (.conflictDup 2 4 4 7)
theorem t189528_ok : checkTreeNode 12 85 14 [1,8,13,5,6,10,2,0,0,4,3] [] [] t189528 = true := by
  decide +kernel
def t189527 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t189527_ok : checkTreeNode 12 85 14 [1,8,0,5,6,10,2,0,0,4,3] [13] [] t189527 = true := by
  decide +kernel
def t163159 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t163159_ok : checkTreeNode 12 85 13 [1,8,0,5,11,0,2,12,6,4,3] [] [] t163159 = true := by
  decide +kernel
def t163158 : CertTree := (.advance 8 11 t189544)
theorem t163158_ok : checkTreeNode 12 85 13 [1,8,0,5,11,12,2,0,6,4,3] [] [] t163158 = true := by
  dsimp only [t163158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189544_ok]
  decide +kernel
def t163157 : CertTree := (.advance 8 11 t189543)
theorem t163157_ok : checkTreeNode 12 85 13 [1,8,12,5,11,0,2,0,6,4,3] [] [] t163157 = true := by
  dsimp only [t163157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189543_ok]
  decide +kernel
def t163156 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t163156_ok : checkTreeNode 12 85 13 [1,8,0,5,11,0,2,0,6,4,3] [12] [] t163156 = true := by
  decide +kernel
def t163155 : CertTree := (.conflictDup 0 4 7 11)
theorem t163155_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,2,12,6,4,3] [] [] t163155 = true := by
  decide +kernel
def t163154 : CertTree := (.advance 8 11 t189542)
theorem t163154_ok : checkTreeNode 12 85 13 [1,8,11,5,0,12,2,0,6,4,3] [] [] t163154 = true := by
  dsimp only [t163154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189542_ok]
  decide +kernel
def t163153 : CertTree := (.advance 8 11 t189541)
theorem t163153_ok : checkTreeNode 12 85 13 [1,8,11,5,12,0,2,0,6,4,3] [] [] t163153 = true := by
  dsimp only [t163153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189541_ok]
  decide +kernel
def t163152 : CertTree := (.dual 48 [(2,p 0x2e5a0e4d11ca40c51852882942),(1,p 0xb9283913c62902946),(2,p 0x5c841c89e3148),(3,p 0x44841c79a2948),(1,p 0x21081a294a)] [])
theorem t163152_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,2,0,6,4,3] [12] [] t163152 = true := by
  decide +kernel
def t163151 : CertTree := (.advance 8 10 t189540)
theorem t163151_ok : checkTreeNode 12 85 13 [1,11,10,5,0,6,2,0,9,4,3] [] [] t163151 = true := by
  dsimp only [t163151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189540_ok]
  decide +kernel
def t163150 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t163150_ok : checkTreeNode 12 85 13 [1,10,0,5,0,6,2,12,9,4,3] [] [] t163150 = true := by
  decide +kernel
def t163149 : CertTree := (.advance 8 10 t189539)
theorem t163149_ok : checkTreeNode 12 85 13 [1,10,0,5,12,6,2,0,9,4,3] [] [] t163149 = true := by
  dsimp only [t163149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189539_ok]
  decide +kernel
def t163148 : CertTree := (.advance 8 10 t189538)
theorem t163148_ok : checkTreeNode 12 85 13 [1,10,12,5,0,6,2,0,9,4,3] [] [] t163148 = true := by
  dsimp only [t163148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189538_ok]
  decide +kernel
def t163147 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163147_ok : checkTreeNode 12 85 13 [1,10,0,5,0,6,2,0,9,4,3] [12] [] t163147 = true := by
  decide +kernel
def t163146 : CertTree := (.conflictDup 1 3 8 11)
theorem t163146_ok : checkTreeNode 12 85 13 [1,10,9,5,0,6,2,0,12,4,3] [] [] t163146 = true := by
  decide +kernel
def t163145 : CertTree := (.conflictDup 2 4 6 8)
theorem t163145_ok : checkTreeNode 12 85 13 [1,10,9,5,0,6,2,12,0,4,3] [] [] t163145 = true := by
  decide +kernel
def t163144 : CertTree := (.conflictDup 0 3 4 7)
theorem t163144_ok : checkTreeNode 12 85 13 [1,10,9,5,12,6,2,0,0,4,3] [] [] t163144 = true := by
  decide +kernel
def t163143 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t163143_ok : checkTreeNode 12 85 13 [1,10,9,5,0,6,2,0,0,4,3] [12] [] t163143 = true := by
  decide +kernel
def t163142 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t163142_ok : checkTreeNode 12 85 13 [1,9,0,5,0,6,2,12,11,4,3] [] [] t163142 = true := by
  decide +kernel
def t163141 : CertTree := (.conflictDup 4 6 8 11)
theorem t163141_ok : checkTreeNode 12 85 13 [1,9,0,5,12,6,2,0,11,4,3] [] [] t163141 = true := by
  decide +kernel
def t163140 : CertTree := (.branch false t189535 [(4,t189536),(7,t189537)])
theorem t163140_ok : checkTreeNode 12 85 13 [1,9,12,5,0,6,2,0,11,4,3] [] [] t163140 = true := by
  dsimp only [t163140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189535_ok,t189536_ok,t189537_ok]
  decide +kernel
def t163139 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163139_ok : checkTreeNode 12 85 13 [1,9,0,5,0,6,2,0,11,4,3] [12] [] t163139 = true := by
  decide +kernel
def t163138 : CertTree := (.conflictDup 4 7 8 11)
theorem t163138_ok : checkTreeNode 12 85 13 [1,9,0,5,11,6,2,0,12,4,3] [] [] t163138 = true := by
  decide +kernel
def t163137 : CertTree := (.dual 21 [(1,p 0xb96940b49c5a4c3c618828c2),(1,p 0xb96940a49c4a4c2c418820c2)] [])
theorem t163137_ok : checkTreeNode 12 85 13 [1,9,0,5,11,6,2,12,0,4,3] [] [] t163137 = true := by
  decide +kernel
def t163136 : CertTree := (.conflictDup 2 4 4 6)
theorem t163136_ok : checkTreeNode 12 85 13 [1,9,12,5,11,6,2,0,0,4,3] [] [] t163136 = true := by
  decide +kernel
def t163135 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t163135_ok : checkTreeNode 12 85 13 [1,9,0,5,11,6,2,0,0,4,3] [12] [] t163135 = true := by
  decide +kernel
def t163134 : CertTree := (.conflictDup 2 4 8 10)
theorem t163134_ok : checkTreeNode 12 85 13 [1,9,11,5,0,6,2,0,12,4,3] [] [] t163134 = true := by
  decide +kernel
def t163133 : CertTree := (.conflictDup 1 3 5 8)
theorem t163133_ok : checkTreeNode 12 85 13 [1,9,11,5,0,6,2,12,0,4,3] [] [] t163133 = true := by
  decide +kernel
def t163132 : CertTree := (.conflictDup 1 3 4 7)
theorem t163132_ok : checkTreeNode 12 85 13 [1,9,11,5,12,6,2,0,0,4,3] [] [] t163132 = true := by
  decide +kernel
def t163131 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t163131_ok : checkTreeNode 12 85 13 [1,9,11,5,0,6,2,0,0,4,3] [12] [] t163131 = true := by
  decide +kernel
def t163130 : CertTree := (.branch false t189531 [(2,t189532),(5,t189533),(7,t189534)])
theorem t163130_ok : checkTreeNode 12 85 13 [1,9,0,5,6,0,2,0,8,4,3] [] [] t163130 = true := by
  dsimp only [t163130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189531_ok,t189532_ok,t189533_ok,t189534_ok]
  decide +kernel
def t163129 : CertTree := (.conflictDup 6 8 8 10)
theorem t163129_ok : checkTreeNode 12 85 13 [1,8,0,5,6,0,2,12,10,4,3] [] [] t163129 = true := by
  decide +kernel
def t163128 : CertTree := (.conflictDup 5 7 8 10)
theorem t163128_ok : checkTreeNode 12 85 13 [1,8,0,5,6,12,2,0,10,4,3] [] [] t163128 = true := by
  decide +kernel
def t163127 : CertTree := (.conflictDup 2 4 8 11)
theorem t163127_ok : checkTreeNode 12 85 13 [1,8,12,5,6,0,2,0,10,4,3] [] [] t163127 = true := by
  decide +kernel
def t163126 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t163126_ok : checkTreeNode 12 85 13 [1,8,0,5,6,0,2,0,10,4,3] [12] [] t163126 = true := by
  decide +kernel
def t163125 : CertTree := (.branch false t189527 [(2,t189528),(7,t189529),(8,t189530)])
theorem t163125_ok : checkTreeNode 12 85 13 [1,8,0,5,6,10,2,0,0,4,3] [] [] t163125 = true := by
  dsimp only [t163125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189527_ok,t189528_ok,t189529_ok,t189530_ok]
  decide +kernel
def t163124 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t163124_ok : checkTreeNode 12 85 13 [1,0,6,5,0,8,2,12,9,4,3] [] [] t163124 = true := by
  decide +kernel
def t163123 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t163123_ok : checkTreeNode 12 85 13 [1,0,6,5,12,8,2,0,9,4,3] [] [] t163123 = true := by
  decide +kernel
def t163122 : CertTree := (.conflictDup 0 2 8 10)
theorem t163122_ok : checkTreeNode 12 85 13 [1,12,6,5,0,8,2,0,9,4,3] [] [] t163122 = true := by
  decide +kernel
def t163121 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t163121_ok : checkTreeNode 12 85 13 [1,0,6,5,0,8,2,0,9,4,3] [12] [] t163121 = true := by
  decide +kernel
def t125225 : CertTree := (.conflictDup 6 8 8 11)
theorem t125225_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,2,11,6,4,3] [] [] t125225 = true := by
  decide +kernel
def t125224 : CertTree := (.conflictDup 5 7 8 11)
theorem t125224_ok : checkTreeNode 12 85 12 [1,8,0,5,0,11,2,0,6,4,3] [] [] t125224 = true := by
  decide +kernel
def t125223 : CertTree := (.branch false t163156 [(2,t163157),(5,t163158),(7,t163159)])
theorem t125223_ok : checkTreeNode 12 85 12 [1,8,0,5,11,0,2,0,6,4,3] [] [] t125223 = true := by
  dsimp only [t125223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163156_ok,t163157_ok,t163158_ok,t163159_ok]
  decide +kernel
def t125222 : CertTree := (.branch false t163152 [(4,t163153),(5,t163154),(7,t163155)])
theorem t125222_ok : checkTreeNode 12 85 12 [1,8,11,5,0,0,2,0,6,4,3] [] [] t125222 = true := by
  dsimp only [t125222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163152_ok,t163153_ok,t163154_ok,t163155_ok]
  decide +kernel
def t125221 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t125221_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,2,0,6,4,3] [11] [] t125221 = true := by
  decide +kernel
def t125220 : CertTree := (.conflictDup 6 8 8 10)
theorem t125220_ok : checkTreeNode 12 85 12 [1,0,10,5,0,6,2,11,9,4,3] [] [] t125220 = true := by
  decide +kernel
def t125219 : CertTree := (.conflictDup 3 5 8 11)
theorem t125219_ok : checkTreeNode 12 85 12 [1,0,10,5,11,6,2,0,9,4,3] [] [] t125219 = true := by
  decide +kernel
def t125218 : CertTree := (.advance 0 2 t163151)
theorem t125218_ok : checkTreeNode 12 85 12 [1,11,10,5,0,6,2,0,9,4,3] [] [] t125218 = true := by
  dsimp only [t125218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163151_ok]
  decide +kernel
def t125217 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t125217_ok : checkTreeNode 12 85 12 [1,0,10,5,0,6,2,0,9,4,3] [11] [] t125217 = true := by
  decide +kernel
def t125216 : CertTree := (.branch false t163147 [(2,t163148),(4,t163149),(7,t163150)])
theorem t125216_ok : checkTreeNode 12 85 12 [1,10,0,5,0,6,2,0,9,4,3] [] [] t125216 = true := by
  dsimp only [t125216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163147_ok,t163148_ok,t163149_ok,t163150_ok]
  decide +kernel
def t125215 : CertTree := (.branch false t163143 [(4,t163144),(7,t163145),(8,t163146)])
theorem t125215_ok : checkTreeNode 12 85 12 [1,10,9,5,0,6,2,0,0,4,3] [] [] t125215 = true := by
  dsimp only [t125215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163143_ok,t163144_ok,t163145_ok,t163146_ok]
  decide +kernel
def t125214 : CertTree := (.branch false t163139 [(2,t163140),(4,t163141),(7,t163142)])
theorem t125214_ok : checkTreeNode 12 85 12 [1,9,0,5,0,6,2,0,11,4,3] [] [] t125214 = true := by
  dsimp only [t125214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163139_ok,t163140_ok,t163141_ok,t163142_ok]
  decide +kernel
def t125213 : CertTree := (.dual 9999 [(667,p 0x5cb4a05a4e2d262241483c518828c2),(166,p 0x5cb4a05a4e2d262239482c418820c2)] [])
theorem t125213_ok : checkTreeNode 12 85 12 [1,9,0,5,0,6,2,11,0,4,3] [] [] t125213 = true := by
  decide +kernel
def t125212 : CertTree := (.branch false t163135 [(2,t163136),(7,t163137),(8,t163138)])
theorem t125212_ok : checkTreeNode 12 85 12 [1,9,0,5,11,6,2,0,0,4,3] [] [] t125212 = true := by
  dsimp only [t125212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163135_ok,t163136_ok,t163137_ok,t163138_ok]
  decide +kernel
def t125211 : CertTree := (.branch false t163131 [(4,t163132),(7,t163133),(8,t163134)])
theorem t125211_ok : checkTreeNode 12 85 12 [1,9,11,5,0,6,2,0,0,4,3] [] [] t125211 = true := by
  dsimp only [t125211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163131_ok,t163132_ok,t163133_ok,t163134_ok]
  decide +kernel
def t125210 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t125210_ok : checkTreeNode 12 85 12 [1,9,0,5,0,6,2,0,0,4,3] [11] [] t125210 = true := by
  decide +kernel
def t125209 : CertTree := (.advance 8 10 t163130)
theorem t125209_ok : checkTreeNode 12 85 12 [1,9,0,5,6,0,2,0,8,4,3] [] [] t125209 = true := by
  dsimp only [t125209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163130_ok]
  decide +kernel
def t125208 : CertTree := (.branch false t163126 [(2,t163127),(5,t163128),(7,t163129)])
theorem t125208_ok : checkTreeNode 12 85 12 [1,8,0,5,6,0,2,0,10,4,3] [] [] t125208 = true := by
  dsimp only [t125208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163126_ok,t163127_ok,t163128_ok,t163129_ok]
  decide +kernel
def t125207 : CertTree := (.advance 5 7 t163125)
theorem t125207_ok : checkTreeNode 12 85 12 [1,8,0,5,6,10,2,0,0,4,3] [] [] t125207 = true := by
  dsimp only [t125207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163125_ok]
  decide +kernel
def t125206 : CertTree := (.branch false t163121 [(1,t163122),(4,t163123),(7,t163124)])
theorem t125206_ok : checkTreeNode 12 85 12 [1,0,6,5,0,8,2,0,9,4,3] [] [] t125206 = true := by
  dsimp only [t125206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163121_ok,t163122_ok,t163123_ok,t163124_ok]
  decide +kernel
def t88309 : CertTree := (.branch false t125221 [(2,t125222),(4,t125223),(5,t125224),(7,t125225)])
theorem t88309_ok : checkTreeNode 12 85 11 [1,8,0,5,0,0,2,0,6,4,3] [] [] t88309 = true := by
  dsimp only [t88309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125221_ok,t125222_ok,t125223_ok,t125224_ok,t125225_ok]
  decide +kernel
def t88308 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t88308_ok : checkTreeNode 12 85 11 [1,0,0,5,0,6,2,10,9,4,3] [] [] t88308 = true := by
  decide +kernel
def t88307 : CertTree := (.conflictDup 4 6 8 11)
theorem t88307_ok : checkTreeNode 12 85 11 [1,0,0,5,10,6,2,0,9,4,3] [] [] t88307 = true := by
  decide +kernel
def t88306 : CertTree := (.branch false t125217 [(1,t125218),(4,t125219),(7,t125220)])
theorem t88306_ok : checkTreeNode 12 85 11 [1,0,10,5,0,6,2,0,9,4,3] [] [] t88306 = true := by
  dsimp only [t88306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125217_ok,t125218_ok,t125219_ok,t125220_ok]
  decide +kernel
def t88305 : CertTree := (.advance 0 2 t125216)
theorem t88305_ok : checkTreeNode 12 85 11 [1,10,0,5,0,6,2,0,9,4,3] [] [] t88305 = true := by
  dsimp only [t88305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125216_ok]
  decide +kernel
def t88304 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t88304_ok : checkTreeNode 12 85 11 [1,0,0,5,0,6,2,0,9,4,3] [10] [] t88304 = true := by
  decide +kernel
def t88303 : CertTree := (.conflictDup 2 4 8 10)
theorem t88303_ok : checkTreeNode 12 85 11 [1,0,9,5,0,6,2,0,10,4,3] [] [] t88303 = true := by
  decide +kernel
def t88302 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t88302_ok : checkTreeNode 12 85 11 [1,0,9,5,0,6,2,10,0,4,3] [] [] t88302 = true := by
  decide +kernel
def t88301 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t88301_ok : checkTreeNode 12 85 11 [1,0,9,5,10,6,2,0,0,4,3] [] [] t88301 = true := by
  decide +kernel
def t88300 : CertTree := (.advance 0 2 t125215)
theorem t88300_ok : checkTreeNode 12 85 11 [1,10,9,5,0,6,2,0,0,4,3] [] [] t88300 = true := by
  dsimp only [t88300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125215_ok]
  decide +kernel
def t88299 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t88299_ok : checkTreeNode 12 85 11 [1,0,9,5,0,6,2,0,0,4,3] [10] [] t88299 = true := by
  decide +kernel
def t88298 : CertTree := (.branch false t125210 [(2,t125211),(4,t125212),(7,t125213),(8,t125214)])
theorem t88298_ok : checkTreeNode 12 85 11 [1,9,0,5,0,6,2,0,0,4,3] [] [] t88298 = true := by
  dsimp only [t88298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125210_ok,t125211_ok,t125212_ok,t125213_ok,t125214_ok]
  decide +kernel
def t88297 : CertTree := (.advance 3 5 t125209)
theorem t88297_ok : checkTreeNode 12 85 11 [1,9,0,5,6,0,2,0,8,4,3] [] [] t88297 = true := by
  dsimp only [t88297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125209_ok]
  decide +kernel
def t88296 : CertTree := (.advance 3 5 t125208)
theorem t88296_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,2,0,10,4,3] [] [] t88296 = true := by
  dsimp only [t88296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125208_ok]
  decide +kernel
def t88295 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88295_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,2,10,0,4,3] [] [] t88295 = true := by
  decide +kernel
def t88294 : CertTree := (.advance 3 5 t125207)
theorem t88294_ok : checkTreeNode 12 85 11 [1,8,0,5,6,10,2,0,0,4,3] [] [] t88294 = true := by
  dsimp only [t88294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125207_ok]
  decide +kernel
def t88293 : CertTree := (.dual 10003 [(714,p 0xbae520e4473143988),(715,p 0xbaa4a0e4473143988)] [])
theorem t88293_ok : checkTreeNode 12 85 11 [1,8,10,5,6,0,2,0,0,4,3] [] [] t88293 = true := by
  decide +kernel
def t88292 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88292_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,2,0,0,4,3] [10] [] t88292 = true := by
  decide +kernel
def t88291 : CertTree := (.advance 2 4 t125206)
theorem t88291_ok : checkTreeNode 12 85 11 [1,0,6,5,0,8,2,0,9,4,3] [] [] t88291 = true := by
  dsimp only [t88291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125206_ok]
  decide +kernel
def t52400 : CertTree := (.advance 8 10 t88309)
theorem t52400_ok : checkTreeNode 12 85 10 [1,8,0,5,0,0,2,0,6,4,3] [] [] t52400 = true := by
  dsimp only [t52400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88309_ok]
  decide +kernel
def t52399 : CertTree := (.branch false t88304 [(1,t88305),(2,t88306),(4,t88307),(7,t88308)])
theorem t52399_ok : checkTreeNode 12 85 10 [1,0,0,5,0,6,2,0,9,4,3] [] [] t52399 = true := by
  dsimp only [t52399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88304_ok,t88305_ok,t88306_ok,t88307_ok,t88308_ok]
  decide +kernel
def t52398 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829089e3882),(625,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t52398_ok : checkTreeNode 12 85 10 [1,0,0,5,0,6,2,9,0,4,3] [] [] t52398 = true := by
  decide +kernel
def t52397 : CertTree := (.dual 33 [(1,p 0xbae5a0e2d0614828941079e3882),(2,p 0x2ea9283884185922082),(2,p 0x1744841c48a1082)] [])
theorem t52397_ok : checkTreeNode 12 85 10 [1,0,0,5,9,6,2,0,0,4,3] [] [] t52397 = true := by
  decide +kernel
def t52396 : CertTree := (.branch false t88299 [(1,t88300),(4,t88301),(7,t88302),(8,t88303)])
theorem t52396_ok : checkTreeNode 12 85 10 [1,0,9,5,0,6,2,0,0,4,3] [] [] t52396 = true := by
  dsimp only [t52396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88299_ok,t88300_ok,t88301_ok,t88302_ok,t88303_ok]
  decide +kernel
def t52395 : CertTree := (.advance 0 2 t88298)
theorem t52395_ok : checkTreeNode 12 85 10 [1,9,0,5,0,6,2,0,0,4,3] [] [] t52395 = true := by
  dsimp only [t52395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88298_ok]
  decide +kernel
def t52394 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t52394_ok : checkTreeNode 12 85 10 [1,0,0,5,0,6,2,0,0,4,3] [9] [] t52394 = true := by
  decide +kernel
def t52393 : CertTree := (.conflictDup 3 5 6 8)
theorem t52393_ok : checkTreeNode 12 85 10 [1,0,0,5,6,0,2,9,8,4,3] [] [] t52393 = true := by
  decide +kernel
def t52392 : CertTree := (.conflictDup 4 6 8 11)
theorem t52392_ok : checkTreeNode 12 85 10 [1,0,0,5,6,9,2,0,8,4,3] [] [] t52392 = true := by
  decide +kernel
def t52391 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t52391_ok : checkTreeNode 12 85 10 [1,0,9,5,6,0,2,0,8,4,3] [] [] t52391 = true := by
  decide +kernel
def t52390 : CertTree := (.advance 0 2 t88297)
theorem t52390_ok : checkTreeNode 12 85 10 [1,9,0,5,6,0,2,0,8,4,3] [] [] t52390 = true := by
  dsimp only [t52390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88297_ok]
  decide +kernel
def t52389 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t52389_ok : checkTreeNode 12 85 10 [1,0,0,5,6,0,2,0,8,4,3] [9] [] t52389 = true := by
  decide +kernel
def t52388 : CertTree := (.branch false t88292 [(2,t88293),(5,t88294),(7,t88295),(8,t88296)])
theorem t52388_ok : checkTreeNode 12 85 10 [1,8,0,5,6,0,2,0,0,4,3] [] [] t52388 = true := by
  dsimp only [t52388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88292_ok,t88293_ok,t88294_ok,t88295_ok,t88296_ok]
  decide +kernel
def t52387 : CertTree := (.conflictDup 2 4 6 8)
theorem t52387_ok : checkTreeNode 12 85 10 [1,0,6,5,0,0,2,9,8,4,3] [] [] t52387 = true := by
  decide +kernel
def t52386 : CertTree := (.conflictDup 2 4 5 7)
theorem t52386_ok : checkTreeNode 12 85 10 [1,0,6,5,0,9,2,0,8,4,3] [] [] t52386 = true := by
  decide +kernel
def t52385 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t52385_ok : checkTreeNode 12 85 10 [1,0,6,5,9,0,2,0,8,4,3] [] [] t52385 = true := by
  decide +kernel
def t52384 : CertTree := (.conflictDup 1 3 8 11)
theorem t52384_ok : checkTreeNode 12 85 10 [1,9,6,5,0,0,2,0,8,4,3] [] [] t52384 = true := by
  decide +kernel
def t52383 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t52383_ok : checkTreeNode 12 85 10 [1,0,6,5,0,0,2,0,8,4,3] [9] [] t52383 = true := by
  decide +kernel
def t52382 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t52382_ok : checkTreeNode 12 85 10 [1,0,6,5,0,0,2,8,9,4,3] [] [] t52382 = true := by
  decide +kernel
def t52381 : CertTree := (.conflictDup 2 4 5 7)
theorem t52381_ok : checkTreeNode 12 85 10 [1,0,6,5,0,9,2,8,0,4,3] [] [] t52381 = true := by
  decide +kernel
def t52380 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t52380_ok : checkTreeNode 12 85 10 [1,0,6,5,9,0,2,8,0,4,3] [] [] t52380 = true := by
  decide +kernel
def t52379 : CertTree := (.conflictDup 0 2 6 8)
theorem t52379_ok : checkTreeNode 12 85 10 [1,9,6,5,0,0,2,8,0,4,3] [] [] t52379 = true := by
  decide +kernel
def t52378 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t52378_ok : checkTreeNode 12 85 10 [1,0,6,5,0,0,2,8,0,4,3] [9] [] t52378 = true := by
  decide +kernel
def t52377 : CertTree := (.advance 5 7 t88291)
theorem t52377_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,2,0,9,4,3] [] [] t52377 = true := by
  dsimp only [t52377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88291_ok]
  decide +kernel
def t52376 : CertTree := (.conflictDup 2 4 6 8)
theorem t52376_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,2,9,0,4,3] [] [] t52376 = true := by
  decide +kernel
def t52375 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t52375_ok : checkTreeNode 12 85 10 [1,0,6,5,9,8,2,0,0,4,3] [] [] t52375 = true := by
  decide +kernel
def t52374 : CertTree := (.conflictDup 0 2 5 7)
theorem t52374_ok : checkTreeNode 12 85 10 [1,9,6,5,0,8,2,0,0,4,3] [] [] t52374 = true := by
  decide +kernel
def t52373 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t52373_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,2,0,0,4,3] [9] [] t52373 = true := by
  decide +kernel
def t27581 : CertTree := (.conflictDup 6 8 8 10)
theorem t27581_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,2,8,6,4,3] [] [] t27581 = true := by
  decide +kernel
def t27580 : CertTree := (.conflictDup 5 7 8 10)
theorem t27580_ok : checkTreeNode 12 85 9 [1,0,0,5,0,8,2,0,6,4,3] [] [] t27580 = true := by
  decide +kernel
def t27579 : CertTree := (.conflictDup 3 5 8 11)
theorem t27579_ok : checkTreeNode 12 85 9 [1,0,0,5,8,0,2,0,6,4,3] [] [] t27579 = true := by
  decide +kernel
def t27578 : CertTree := (.conflictDup 2 4 8 11)
theorem t27578_ok : checkTreeNode 12 85 9 [1,0,8,5,0,0,2,0,6,4,3] [] [] t27578 = true := by
  decide +kernel
def t27577 : CertTree := (.advance 0 2 t52400)
theorem t27577_ok : checkTreeNode 12 85 9 [1,8,0,5,0,0,2,0,6,4,3] [] [] t27577 = true := by
  dsimp only [t27577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52400_ok]
  decide +kernel
def t27576 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t27576_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,2,0,6,4,3] [8] [] t27576 = true := by
  decide +kernel
def t27575 : CertTree := (.branch false t52394 [(1,t52395),(2,t52396),(4,t52397),(7,t52398),(8,t52399)])
theorem t27575_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,2,0,0,4,3] [] [] t27575 = true := by
  dsimp only [t27575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52394_ok,t52395_ok,t52396_ok,t52397_ok,t52398_ok,t52399_ok]
  decide +kernel
def t27574 : CertTree := (.branch false t52389 [(1,t52390),(2,t52391),(5,t52392),(7,t52393)])
theorem t27574_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,2,0,8,4,3] [] [] t27574 = true := by
  dsimp only [t27574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52389_ok,t52390_ok,t52391_ok,t52392_ok,t52393_ok]
  decide +kernel
def t27573 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t27573_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,2,8,0,4,3] [] [] t27573 = true := by
  decide +kernel
def t27572 : CertTree := (.dual 9999 [(588,p 0xbae5a0e290610828841079e3882),(1177,p 0x1744841c38a1082),(294,p 0xa1082)] [])
theorem t27572_ok : checkTreeNode 12 85 9 [1,0,0,5,6,8,2,0,0,4,3] [] [] t27572 = true := by
  decide +kernel
def t27571 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27571_ok : checkTreeNode 12 85 9 [1,0,8,5,6,0,2,0,0,4,3] [] [] t27571 = true := by
  decide +kernel
def t27570 : CertTree := (.advance 0 2 t52388)
theorem t27570_ok : checkTreeNode 12 85 9 [1,8,0,5,6,0,2,0,0,4,3] [] [] t27570 = true := by
  dsimp only [t27570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52388_ok]
  decide +kernel
def t27569 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t27569_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,2,0,0,4,3] [8] [] t27569 = true := by
  decide +kernel
def t27568 : CertTree := (.branch false t52383 [(1,t52384),(4,t52385),(5,t52386),(7,t52387)])
theorem t27568_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,2,0,8,4,3] [] [] t27568 = true := by
  dsimp only [t27568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52383_ok,t52384_ok,t52385_ok,t52386_ok,t52387_ok]
  decide +kernel
def t27567 : CertTree := (.branch false t52378 [(1,t52379),(4,t52380),(5,t52381),(8,t52382)])
theorem t27567_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,2,8,0,4,3] [] [] t27567 = true := by
  dsimp only [t27567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52378_ok,t52379_ok,t52380_ok,t52381_ok,t52382_ok]
  decide +kernel
def t27566 : CertTree := (.branch false t52373 [(1,t52374),(4,t52375),(7,t52376),(8,t52377)])
theorem t27566_ok : checkTreeNode 12 85 9 [1,0,6,5,0,8,2,0,0,4,3] [] [] t27566 = true := by
  dsimp only [t27566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52373_ok,t52374_ok,t52375_ok,t52376_ok,t52377_ok]
  decide +kernel
def t27565 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27565_ok : checkTreeNode 12 85 9 [1,0,6,5,8,0,2,0,0,4,3] [] [] t27565 = true := by
  decide +kernel
def t27564 : CertTree := (.dual 10000 [(3333,p 0x1744841c79a2948),(3334,p 0x4210)] [])
theorem t27564_ok : checkTreeNode 12 85 9 [1,8,6,5,0,0,2,0,0,4,3] [] [] t27564 = true := by
  decide +kernel
def t27563 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t27563_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,2,0,0,4,3] [8] [] t27563 = true := by
  decide +kernel
def t13891 : CertTree := (.branch false t27576 [(1,t27577),(2,t27578),(4,t27579),(5,t27580),(7,t27581)])
theorem t13891_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,2,0,6,4,3] [] [] t13891 = true := by
  dsimp only [t13891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27576_ok,t27577_ok,t27578_ok,t27579_ok,t27580_ok,t27581_ok]
  decide +kernel
def t13890 : CertTree := (.advance 5 7 t27575)
theorem t13890_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,2,0,0,4,3] [] [] t13890 = true := by
  dsimp only [t13890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27575_ok]
  decide +kernel
def t13889 : CertTree := (.branch false t27569 [(1,t27570),(2,t27571),(5,t27572),(7,t27573),(8,t27574)])
theorem t13889_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,2,0,0,4,3] [] [] t13889 = true := by
  dsimp only [t13889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27569_ok,t27570_ok,t27571_ok,t27572_ok,t27573_ok,t27574_ok]
  decide +kernel
def t13888 : CertTree := (.branch false t27563 [(1,t27564),(4,t27565),(5,t27566),(7,t27567),(8,t27568)])
theorem t13888_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,2,0,0,4,3] [] [] t13888 = true := by
  dsimp only [t13888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27563_ok,t27564_ok,t27565_ok,t27566_ok,t27567_ok,t27568_ok]
  decide +kernel
def t6285 : CertTree := (.advance 9 11 t13891)
theorem t6285_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,6,4,3] [] [] t6285 = true := by
  dsimp only [t6285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13891_ok]
  decide +kernel
def t6284 : CertTree := (.dual 10005 [(280,p 0x172d281693974482907962882),(124,p 0x172d281693954472905962882),(403,p 0x172d281693934472905962882),(125,p 0x172d281693934472905922082),(93,p 0x34529438a1082),(1211,p 0x38a1082),(93,p 0xa1082)] [])
theorem t6284_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,6,0,4,3] [] [] t6284 = true := by
  decide +kernel
def t6283 : CertTree := (.advance 9 11 t13890)
theorem t6283_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,2,0,0,4,3] [] [] t6283 = true := by
  dsimp only [t6283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13890_ok]
  decide +kernel
def t6282 : CertTree := (.advance 9 11 t13889)
theorem t6282_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,2,0,0,4,3] [] [] t6282 = true := by
  dsimp only [t6282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13889_ok]
  decide +kernel
def t6281 : CertTree := (.advance 9 11 t13888)
theorem t6281_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,2,0,0,4,3] [] [] t6281 = true := by
  dsimp only [t6281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13888_ok]
  decide +kernel
def t6280 : CertTree := (.conflictDup 0 2 9 11)
theorem t6280_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,2,0,0,4,3] [] [] t6280 = true := by
  decide +kernel
def t6279 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t6279_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,0,4,3] [6] [] t6279 = true := by
  decide +kernel
def t2328 : CertTree := (.branch false t6279 [(1,t6280),(2,t6281),(4,t6282),(5,t6283),(7,t6284),(8,t6285)])
theorem t2328_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,2,0,0,4,3] [] [] t2328 = true := by
  dsimp only [t2328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6279_ok,t6280_ok,t6281_ok,t6282_ok,t6283_ok,t6284_ok,t6285_ok]
  decide +kernel
end Pure12L85
