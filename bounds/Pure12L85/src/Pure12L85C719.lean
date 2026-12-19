import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211111 : CertTree := (.conflictDup 2 5 7 11)
theorem t211111_ok : checkTreeNode 12 85 18 [4,1,17,6,7,8,10,16,3,9,2] [] [] t211111 = true := by
  decide +kernel
def t211110 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211110_ok : checkTreeNode 12 85 18 [4,1,0,6,7,8,10,16,3,9,2] [17] [] t211110 = true := by
  decide +kernel
def t210851 : CertTree := (.branch false t211110 [(2,t211111)])
theorem t210851_ok : checkTreeNode 12 85 17 [4,1,0,6,7,8,10,16,3,9,2] [] [] t210851 = true := by
  dsimp only [t210851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211110_ok,t211111_ok]
  decide +kernel
def t210850 : CertTree := (.conflictDup 0 3 3 6)
theorem t210850_ok : checkTreeNode 12 85 17 [4,1,16,6,7,8,10,0,3,9,2] [] [] t210850 = true := by
  decide +kernel
def t210849 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210849_ok : checkTreeNode 12 85 17 [4,1,0,6,7,8,10,0,3,9,2] [16] [] t210849 = true := by
  decide +kernel
def t210069 : CertTree := (.conflictDup 5 7 7 9)
theorem t210069_ok : checkTreeNode 12 85 16 [4,1,0,6,7,10,8,15,3,9,2] [] [] t210069 = true := by
  decide +kernel
def t210068 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t210068_ok : checkTreeNode 12 85 16 [4,1,15,6,7,10,8,0,3,9,2] [] [] t210068 = true := by
  decide +kernel
def t210067 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210067_ok : checkTreeNode 12 85 16 [4,1,0,6,7,10,8,0,3,9,2] [15] [] t210067 = true := by
  decide +kernel
def t210066 : CertTree := (.branch false t210849 [(2,t210850),(7,t210851)])
theorem t210066_ok : checkTreeNode 12 85 16 [4,1,0,6,7,8,10,0,3,9,2] [] [] t210066 = true := by
  dsimp only [t210066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210849_ok,t210850_ok,t210851_ok]
  decide +kernel
def t207616 : CertTree := (.conflictDup 3 6 7 11)
theorem t207616_ok : checkTreeNode 12 85 15 [4,1,0,6,12,9,7,14,3,8,2] [] [] t207616 = true := by
  decide +kernel
def t207615 : CertTree := (.conflictDup 1 4 4 6)
theorem t207615_ok : checkTreeNode 12 85 15 [4,1,14,6,12,9,7,0,3,8,2] [] [] t207615 = true := by
  decide +kernel
def t207614 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207614_ok : checkTreeNode 12 85 15 [4,1,0,6,12,9,7,0,3,8,2] [14] [] t207614 = true := by
  decide +kernel
def t207613 : CertTree := (.conflictDup 3 6 7 11)
theorem t207613_ok : checkTreeNode 12 85 15 [4,1,0,6,9,12,7,14,3,8,2] [] [] t207613 = true := by
  decide +kernel
def t207612 : CertTree := (.conflictDup 0 3 5 7)
theorem t207612_ok : checkTreeNode 12 85 15 [4,1,14,6,9,12,7,0,3,8,2] [] [] t207612 = true := by
  decide +kernel
def t207611 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207611_ok : checkTreeNode 12 85 15 [4,1,0,6,9,12,7,0,3,8,2] [14] [] t207611 = true := by
  decide +kernel
def t207610 : CertTree := (.conflictDup 3 6 7 10)
theorem t207610_ok : checkTreeNode 12 85 15 [4,1,0,6,12,7,9,14,3,8,2] [] [] t207610 = true := by
  decide +kernel
def t207609 : CertTree := (.conflictDup 0 3 4 6)
theorem t207609_ok : checkTreeNode 12 85 15 [4,1,14,6,12,7,9,0,3,8,2] [] [] t207609 = true := by
  decide +kernel
def t207608 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207608_ok : checkTreeNode 12 85 15 [4,1,0,6,12,7,9,0,3,8,2] [14] [] t207608 = true := by
  decide +kernel
def t207607 : CertTree := (.branch false t210067 [(2,t210068),(7,t210069)])
theorem t207607_ok : checkTreeNode 12 85 15 [4,1,0,6,7,10,8,0,3,9,2] [] [] t207607 = true := by
  dsimp only [t207607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210067_ok,t210068_ok,t210069_ok]
  decide +kernel
def t207606 : CertTree := (.advance 4 6 t210066)
theorem t207606_ok : checkTreeNode 12 85 15 [4,1,0,6,7,8,10,0,3,9,2] [] [] t207606 = true := by
  dsimp only [t207606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210066_ok]
  decide +kernel
def t200760 : CertTree := (.branch false t207614 [(2,t207615),(7,t207616)])
theorem t200760_ok : checkTreeNode 12 85 14 [4,1,0,6,12,9,7,0,3,8,2] [] [] t200760 = true := by
  dsimp only [t200760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207614_ok,t207615_ok,t207616_ok]
  decide +kernel
def t200759 : CertTree := (.branch false t207611 [(2,t207612),(7,t207613)])
theorem t200759_ok : checkTreeNode 12 85 14 [4,1,0,6,9,12,7,0,3,8,2] [] [] t200759 = true := by
  dsimp only [t200759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207611_ok,t207612_ok,t207613_ok]
  decide +kernel
def t200758 : CertTree := (.conflictDup 4 7 7 10)
theorem t200758_ok : checkTreeNode 12 85 14 [4,1,0,6,10,8,7,13,3,9,2] [] [] t200758 = true := by
  decide +kernel
def t200757 : CertTree := (.conflictDup 1 3 8 11)
theorem t200757_ok : checkTreeNode 12 85 14 [4,1,13,6,10,8,7,0,3,9,2] [] [] t200757 = true := by
  decide +kernel
def t200756 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200756_ok : checkTreeNode 12 85 14 [4,1,0,6,10,8,7,0,3,9,2] [13] [] t200756 = true := by
  decide +kernel
def t200755 : CertTree := (.branch false t207608 [(2,t207609),(7,t207610)])
theorem t200755_ok : checkTreeNode 12 85 14 [4,1,0,6,12,7,9,0,3,8,2] [] [] t200755 = true := by
  dsimp only [t200755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207608_ok,t207609_ok,t207610_ok]
  decide +kernel
def t200754 : CertTree := (.conflictDup 4 7 7 10)
theorem t200754_ok : checkTreeNode 12 85 14 [4,1,0,6,10,7,8,13,3,9,2] [] [] t200754 = true := by
  decide +kernel
def t200753 : CertTree := (.conflictDup 1 3 8 11)
theorem t200753_ok : checkTreeNode 12 85 14 [4,1,13,6,10,7,8,0,3,9,2] [] [] t200753 = true := by
  decide +kernel
def t200752 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200752_ok : checkTreeNode 12 85 14 [4,1,0,6,10,7,8,0,3,9,2] [13] [] t200752 = true := by
  decide +kernel
def t200751 : CertTree := (.advance 8 11 t207607)
theorem t200751_ok : checkTreeNode 12 85 14 [4,1,0,6,7,10,8,0,3,9,2] [] [] t200751 = true := by
  dsimp only [t200751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207607_ok]
  decide +kernel
def t200750 : CertTree := (.advance 8 11 t207606)
theorem t200750_ok : checkTreeNode 12 85 14 [4,1,0,6,7,8,10,0,3,9,2] [] [] t200750 = true := by
  dsimp only [t200750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207606_ok]
  decide +kernel
def t184731 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t184731_ok : checkTreeNode 12 85 13 [4,1,0,6,0,9,7,12,3,8,2] [] [] t184731 = true := by
  decide +kernel
def t184730 : CertTree := (.advance 8 11 t200760)
theorem t184730_ok : checkTreeNode 12 85 13 [4,1,0,6,12,9,7,0,3,8,2] [] [] t184730 = true := by
  dsimp only [t184730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200760_ok]
  decide +kernel
def t184729 : CertTree := (.conflictDup 1 3 8 11)
theorem t184729_ok : checkTreeNode 12 85 13 [4,1,12,6,0,9,7,0,3,8,2] [] [] t184729 = true := by
  decide +kernel
def t184728 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184728_ok : checkTreeNode 12 85 13 [4,1,0,6,0,9,7,0,3,8,2] [12] [] t184728 = true := by
  decide +kernel
def t184727 : CertTree := (.conflictDup 3 5 7 9)
theorem t184727_ok : checkTreeNode 12 85 13 [4,1,0,6,9,0,7,12,3,8,2] [] [] t184727 = true := by
  decide +kernel
def t184726 : CertTree := (.advance 8 11 t200759)
theorem t184726_ok : checkTreeNode 12 85 13 [4,1,0,6,9,12,7,0,3,8,2] [] [] t184726 = true := by
  dsimp only [t184726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200759_ok]
  decide +kernel
def t184725 : CertTree := (.conflictDup 1 3 8 11)
theorem t184725_ok : checkTreeNode 12 85 13 [4,1,12,6,9,0,7,0,3,8,2] [] [] t184725 = true := by
  decide +kernel
def t184724 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184724_ok : checkTreeNode 12 85 13 [4,1,0,6,9,0,7,0,3,8,2] [12] [] t184724 = true := by
  decide +kernel
def t184723 : CertTree := (.branch false t200756 [(2,t200757),(7,t200758)])
theorem t184723_ok : checkTreeNode 12 85 13 [4,1,0,6,10,8,7,0,3,9,2] [] [] t184723 = true := by
  dsimp only [t184723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200756_ok,t200757_ok,t200758_ok]
  decide +kernel
def t184722 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t184722_ok : checkTreeNode 12 85 13 [4,1,0,6,0,7,9,12,3,8,2] [] [] t184722 = true := by
  decide +kernel
def t184721 : CertTree := (.advance 8 11 t200755)
theorem t184721_ok : checkTreeNode 12 85 13 [4,1,0,6,12,7,9,0,3,8,2] [] [] t184721 = true := by
  dsimp only [t184721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200755_ok]
  decide +kernel
def t184720 : CertTree := (.conflictDup 1 3 8 11)
theorem t184720_ok : checkTreeNode 12 85 13 [4,1,12,6,0,7,9,0,3,8,2] [] [] t184720 = true := by
  decide +kernel
def t184719 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184719_ok : checkTreeNode 12 85 13 [4,1,0,6,0,7,9,0,3,8,2] [12] [] t184719 = true := by
  decide +kernel
def t184718 : CertTree := (.branch false t200752 [(2,t200753),(7,t200754)])
theorem t184718_ok : checkTreeNode 12 85 13 [4,1,0,6,10,7,8,0,3,9,2] [] [] t184718 = true := by
  dsimp only [t184718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200752_ok,t200753_ok,t200754_ok]
  decide +kernel
def t184717 : CertTree := (.advance 3 5 t200751)
theorem t184717_ok : checkTreeNode 12 85 13 [4,1,0,6,7,10,8,0,3,9,2] [] [] t184717 = true := by
  dsimp only [t184717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200751_ok]
  decide +kernel
def t184716 : CertTree := (.advance 3 5 t200750)
theorem t184716_ok : checkTreeNode 12 85 13 [4,1,0,6,7,8,10,0,3,9,2] [] [] t184716 = true := by
  dsimp only [t184716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200750_ok]
  decide +kernel
def t155363 : CertTree := (.branch false t184728 [(2,t184729),(4,t184730),(7,t184731)])
theorem t155363_ok : checkTreeNode 12 85 12 [4,1,0,6,0,9,7,0,3,8,2] [] [] t155363 = true := by
  dsimp only [t155363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184728_ok,t184729_ok,t184730_ok,t184731_ok]
  decide +kernel
def t155362 : CertTree := (.branch false t184724 [(2,t184725),(5,t184726),(7,t184727)])
theorem t155362_ok : checkTreeNode 12 85 12 [4,1,0,6,9,0,7,0,3,8,2] [] [] t155362 = true := by
  dsimp only [t155362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184724_ok,t184725_ok,t184726_ok,t184727_ok]
  decide +kernel
def t155361 : CertTree := (.advance 8 10 t184723)
theorem t155361_ok : checkTreeNode 12 85 12 [4,1,0,6,10,8,7,0,3,9,2] [] [] t155361 = true := by
  dsimp only [t155361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184723_ok]
  decide +kernel
def t155360 : CertTree := (.conflictDup 4 7 7 10)
theorem t155360_ok : checkTreeNode 12 85 12 [4,1,0,6,8,9,7,11,3,10,2] [] [] t155360 = true := by
  decide +kernel
def t155359 : CertTree := (.conflictDup 1 3 9 11)
theorem t155359_ok : checkTreeNode 12 85 12 [4,1,11,6,8,9,7,0,3,10,2] [] [] t155359 = true := by
  decide +kernel
def t155358 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t155358_ok : checkTreeNode 12 85 12 [4,1,0,6,8,9,7,0,3,10,2] [11] [] t155358 = true := by
  decide +kernel
def t155357 : CertTree := (.branch false t184719 [(2,t184720),(4,t184721),(7,t184722)])
theorem t155357_ok : checkTreeNode 12 85 12 [4,1,0,6,0,7,9,0,3,8,2] [] [] t155357 = true := by
  dsimp only [t155357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184719_ok,t184720_ok,t184721_ok,t184722_ok]
  decide +kernel
def t155356 : CertTree := (.advance 8 10 t184718)
theorem t155356_ok : checkTreeNode 12 85 12 [4,1,0,6,10,7,8,0,3,9,2] [] [] t155356 = true := by
  dsimp only [t155356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184718_ok]
  decide +kernel
def t155355 : CertTree := (.advance 8 10 t184717)
theorem t155355_ok : checkTreeNode 12 85 12 [4,1,0,6,7,10,8,0,3,9,2] [] [] t155355 = true := by
  dsimp only [t155355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184717_ok]
  decide +kernel
def t155354 : CertTree := (.advance 8 10 t184716)
theorem t155354_ok : checkTreeNode 12 85 12 [4,1,0,6,7,8,10,0,3,9,2] [] [] t155354 = true := by
  dsimp only [t155354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184716_ok]
  decide +kernel
def t115274 : CertTree := (.advance 8 10 t155363)
theorem t115274_ok : checkTreeNode 12 85 11 [4,1,0,6,0,9,7,0,3,8,2] [] [] t115274 = true := by
  dsimp only [t115274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155363_ok]
  decide +kernel
def t115273 : CertTree := (.advance 8 10 t155362)
theorem t115273_ok : checkTreeNode 12 85 11 [4,1,0,6,9,0,7,0,3,8,2] [] [] t115273 = true := by
  dsimp only [t115273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155362_ok]
  decide +kernel
def t115272 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115272_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,7,10,3,9,2] [] [] t115272 = true := by
  decide +kernel
def t115271 : CertTree := (.advance 9 11 t155361)
theorem t115271_ok : checkTreeNode 12 85 11 [4,1,0,6,10,8,7,0,3,9,2] [] [] t115271 = true := by
  dsimp only [t115271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155361_ok]
  decide +kernel
def t115270 : CertTree := (.conflictDup 1 3 9 11)
theorem t115270_ok : checkTreeNode 12 85 11 [4,1,10,6,0,8,7,0,3,9,2] [] [] t115270 = true := by
  decide +kernel
def t115269 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115269_ok : checkTreeNode 12 85 11 [4,1,0,6,0,8,7,0,3,9,2] [10] [] t115269 = true := by
  decide +kernel
def t115268 : CertTree := (.branch false t155358 [(2,t155359),(7,t155360)])
theorem t115268_ok : checkTreeNode 12 85 11 [4,1,0,6,8,9,7,0,3,10,2] [] [] t115268 = true := by
  dsimp only [t115268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155358_ok,t155359_ok,t155360_ok]
  decide +kernel
def t115267 : CertTree := (.conflictDup 4 6 6 8)
theorem t115267_ok : checkTreeNode 12 85 11 [4,1,0,6,8,9,7,10,3,0,2] [] [] t115267 = true := by
  decide +kernel
def t115266 : CertTree := (.conflictDup 2 4 5 7)
theorem t115266_ok : checkTreeNode 12 85 11 [4,1,10,6,8,9,7,0,3,0,2] [] [] t115266 = true := by
  decide +kernel
def t115265 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115265_ok : checkTreeNode 12 85 11 [4,1,0,6,8,9,7,0,3,0,2] [10] [] t115265 = true := by
  decide +kernel
def t115264 : CertTree := (.advance 8 10 t155357)
theorem t115264_ok : checkTreeNode 12 85 11 [4,1,0,6,0,7,9,0,3,8,2] [] [] t115264 = true := by
  dsimp only [t115264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155357_ok]
  decide +kernel
def t115263 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115263_ok : checkTreeNode 12 85 11 [4,1,0,6,0,7,8,10,3,9,2] [] [] t115263 = true := by
  decide +kernel
def t115262 : CertTree := (.advance 9 11 t155356)
theorem t115262_ok : checkTreeNode 12 85 11 [4,1,0,6,10,7,8,0,3,9,2] [] [] t115262 = true := by
  dsimp only [t115262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155356_ok]
  decide +kernel
def t115261 : CertTree := (.conflictDup 1 3 9 11)
theorem t115261_ok : checkTreeNode 12 85 11 [4,1,10,6,0,7,8,0,3,9,2] [] [] t115261 = true := by
  decide +kernel
def t115260 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115260_ok : checkTreeNode 12 85 11 [4,1,0,6,0,7,8,0,3,9,2] [10] [] t115260 = true := by
  decide +kernel
def t115259 : CertTree := (.conflictDup 7 9 9 11)
theorem t115259_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,0,9,3,10,2] [] [] t115259 = true := by
  decide +kernel
def t115258 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115258_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,10,9,3,0,2] [] [] t115258 = true := by
  decide +kernel
def t115257 : CertTree := (.conflictDup 0 3 4 6)
theorem t115257_ok : checkTreeNode 12 85 11 [4,1,10,6,8,7,0,9,3,0,2] [] [] t115257 = true := by
  decide +kernel
def t115256 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115256_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,0,9,3,0,2] [10] [] t115256 = true := by
  decide +kernel
def t115255 : CertTree := (.conflictDup 4 6 8 11)
theorem t115255_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,9,0,3,10,2] [] [] t115255 = true := by
  decide +kernel
def t115254 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115254_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,9,10,3,0,2] [] [] t115254 = true := by
  decide +kernel
def t115253 : CertTree := (.conflictDup 2 4 5 7)
theorem t115253_ok : checkTreeNode 12 85 11 [4,1,10,6,8,7,9,0,3,0,2] [] [] t115253 = true := by
  decide +kernel
def t115252 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115252_ok : checkTreeNode 12 85 11 [4,1,0,6,8,7,9,0,3,0,2] [10] [] t115252 = true := by
  decide +kernel
def t115251 : CertTree := (.conflictDup 3 5 7 9)
theorem t115251_ok : checkTreeNode 12 85 11 [4,1,0,6,7,0,8,10,3,9,2] [] [] t115251 = true := by
  decide +kernel
def t115250 : CertTree := (.advance 9 11 t155355)
theorem t115250_ok : checkTreeNode 12 85 11 [4,1,0,6,7,10,8,0,3,9,2] [] [] t115250 = true := by
  dsimp only [t115250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155355_ok]
  decide +kernel
def t115249 : CertTree := (.conflictDup 1 3 9 11)
theorem t115249_ok : checkTreeNode 12 85 11 [4,1,10,6,7,0,8,0,3,9,2] [] [] t115249 = true := by
  decide +kernel
def t115248 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115248_ok : checkTreeNode 12 85 11 [4,1,0,6,7,0,8,0,3,9,2] [10] [] t115248 = true := by
  decide +kernel
def t115247 : CertTree := (.conflictDup 3 5 8 10)
theorem t115247_ok : checkTreeNode 12 85 11 [4,1,0,6,7,9,8,0,3,10,2] [] [] t115247 = true := by
  decide +kernel
def t115246 : CertTree := (.conflictDup 3 5 7 9)
theorem t115246_ok : checkTreeNode 12 85 11 [4,1,0,6,7,9,8,10,3,0,2] [] [] t115246 = true := by
  decide +kernel
def t115245 : CertTree := (.conflictDup 1 4 5 7)
theorem t115245_ok : checkTreeNode 12 85 11 [4,1,10,6,7,9,8,0,3,0,2] [] [] t115245 = true := by
  decide +kernel
def t115244 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115244_ok : checkTreeNode 12 85 11 [4,1,0,6,7,9,8,0,3,0,2] [10] [] t115244 = true := by
  decide +kernel
def t115243 : CertTree := (.conflictDup 3 5 7 9)
theorem t115243_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,0,10,3,9,2] [] [] t115243 = true := by
  decide +kernel
def t115242 : CertTree := (.advance 9 11 t155354)
theorem t115242_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,10,0,3,9,2] [] [] t115242 = true := by
  dsimp only [t115242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155354_ok]
  decide +kernel
def t115241 : CertTree := (.conflictDup 1 3 9 11)
theorem t115241_ok : checkTreeNode 12 85 11 [4,1,10,6,7,8,0,0,3,9,2] [] [] t115241 = true := by
  decide +kernel
def t115240 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t115240_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,0,0,3,9,2] [10] [] t115240 = true := by
  decide +kernel
def t115239 : CertTree := (.conflictDup 7 9 9 11)
theorem t115239_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,0,9,3,10,2] [] [] t115239 = true := by
  decide +kernel
def t115238 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115238_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,10,9,3,0,2] [] [] t115238 = true := by
  decide +kernel
def t115237 : CertTree := (.conflictDup 0 3 4 6)
theorem t115237_ok : checkTreeNode 12 85 11 [4,1,10,6,7,8,0,9,3,0,2] [] [] t115237 = true := by
  decide +kernel
def t115236 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115236_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,0,9,3,0,2] [10] [] t115236 = true := by
  decide +kernel
def t115235 : CertTree := (.conflictDup 4 6 8 11)
theorem t115235_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,9,0,3,10,2] [] [] t115235 = true := by
  decide +kernel
def t115234 : CertTree := (.conflictDup 3 5 7 9)
theorem t115234_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,9,10,3,0,2] [] [] t115234 = true := by
  decide +kernel
def t115233 : CertTree := (.conflictDup 1 4 5 7)
theorem t115233_ok : checkTreeNode 12 85 11 [4,1,10,6,7,8,9,0,3,0,2] [] [] t115233 = true := by
  decide +kernel
def t115232 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115232_ok : checkTreeNode 12 85 11 [4,1,0,6,7,8,9,0,3,0,2] [10] [] t115232 = true := by
  decide +kernel
def t76031 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76031_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,7,9,3,8,2] [] [] t76031 = true := by
  decide +kernel
def t76030 : CertTree := (.advance 9 11 t115274)
theorem t76030_ok : checkTreeNode 12 85 10 [4,1,0,6,0,9,7,0,3,8,2] [] [] t76030 = true := by
  dsimp only [t76030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115274_ok]
  decide +kernel
def t76029 : CertTree := (.advance 9 11 t115273)
theorem t76029_ok : checkTreeNode 12 85 10 [4,1,0,6,9,0,7,0,3,8,2] [] [] t76029 = true := by
  dsimp only [t76029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115273_ok]
  decide +kernel
def t76028 : CertTree := (.conflictDup 1 3 9 11)
theorem t76028_ok : checkTreeNode 12 85 10 [4,1,9,6,0,0,7,0,3,8,2] [] [] t76028 = true := by
  decide +kernel
def t76027 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76027_ok : checkTreeNode 12 85 10 [4,1,0,6,0,0,7,0,3,8,2] [9] [] t76027 = true := by
  decide +kernel
def t76026 : CertTree := (.branch false t115269 [(2,t115270),(4,t115271),(7,t115272)])
theorem t76026_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,7,0,3,9,2] [] [] t76026 = true := by
  dsimp only [t76026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115269_ok,t115270_ok,t115271_ok,t115272_ok]
  decide +kernel
def t76025 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76025_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,7,9,3,0,2] [] [] t76025 = true := by
  decide +kernel
def t76024 : CertTree := (.conflictDup 3 5 5 7)
theorem t76024_ok : checkTreeNode 12 85 10 [4,1,0,6,9,8,7,0,3,0,2] [] [] t76024 = true := by
  decide +kernel
def t76023 : CertTree := (.conflictDup 2 4 5 7)
theorem t76023_ok : checkTreeNode 12 85 10 [4,1,9,6,0,8,7,0,3,0,2] [] [] t76023 = true := by
  decide +kernel
def t76022 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76022_ok : checkTreeNode 12 85 10 [4,1,0,6,0,8,7,0,3,0,2] [9] [] t76022 = true := by
  decide +kernel
def t76021 : CertTree := (.conflictDup 3 5 8 11)
theorem t76021_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,7,0,3,9,2] [] [] t76021 = true := by
  decide +kernel
def t76020 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t76020_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,7,9,3,0,2] [] [] t76020 = true := by
  decide +kernel
def t76019 : CertTree := (.branch false t115265 [(2,t115266),(7,t115267),(9,t115268)])
theorem t76019_ok : checkTreeNode 12 85 10 [4,1,0,6,8,9,7,0,3,0,2] [] [] t76019 = true := by
  dsimp only [t76019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115265_ok,t115266_ok,t115267_ok,t115268_ok]
  decide +kernel
def t76018 : CertTree := (.conflictDup 0 3 3 5)
theorem t76018_ok : checkTreeNode 12 85 10 [4,1,9,6,8,0,7,0,3,0,2] [] [] t76018 = true := by
  decide +kernel
def t76017 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76017_ok : checkTreeNode 12 85 10 [4,1,0,6,8,0,7,0,3,0,2] [9] [] t76017 = true := by
  decide +kernel
def t76016 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2),(1,p 0x294a)] [])
theorem t76016_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,0,9,3,8,2] [] [] t76016 = true := by
  decide +kernel
def t76015 : CertTree := (.advance 9 11 t115264)
theorem t76015_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,9,0,3,8,2] [] [] t76015 = true := by
  dsimp only [t76015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115264_ok]
  decide +kernel
def t76014 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t76014_ok : checkTreeNode 12 85 10 [4,1,0,6,9,7,0,0,3,8,2] [] [] t76014 = true := by
  decide +kernel
def t76013 : CertTree := (.conflictDup 1 3 9 11)
theorem t76013_ok : checkTreeNode 12 85 10 [4,1,9,6,0,7,0,0,3,8,2] [] [] t76013 = true := by
  decide +kernel
def t76012 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76012_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,0,0,3,8,2] [9] [] t76012 = true := by
  decide +kernel
def t76011 : CertTree := (.branch false t115260 [(2,t115261),(4,t115262),(7,t115263)])
theorem t76011_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,0,3,9,2] [] [] t76011 = true := by
  dsimp only [t76011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115260_ok,t115261_ok,t115262_ok,t115263_ok]
  decide +kernel
def t76010 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76010_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,9,3,0,2] [] [] t76010 = true := by
  decide +kernel
def t76009 : CertTree := (.conflictDup 3 5 5 7)
theorem t76009_ok : checkTreeNode 12 85 10 [4,1,0,6,9,7,8,0,3,0,2] [] [] t76009 = true := by
  decide +kernel
def t76008 : CertTree := (.conflictDup 2 4 5 7)
theorem t76008_ok : checkTreeNode 12 85 10 [4,1,9,6,0,7,8,0,3,0,2] [] [] t76008 = true := by
  decide +kernel
def t76007 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76007_ok : checkTreeNode 12 85 10 [4,1,0,6,0,7,8,0,3,0,2] [9] [] t76007 = true := by
  decide +kernel
def t76006 : CertTree := (.conflictDup 3 5 8 11)
theorem t76006_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,0,3,9,2] [] [] t76006 = true := by
  decide +kernel
def t76005 : CertTree := (.branch false t115256 [(2,t115257),(6,t115258),(9,t115259)])
theorem t76005_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,9,3,0,2] [] [] t76005 = true := by
  dsimp only [t76005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115256_ok,t115257_ok,t115258_ok,t115259_ok]
  decide +kernel
def t76004 : CertTree := (.branch false t115252 [(2,t115253),(7,t115254),(9,t115255)])
theorem t76004_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,9,0,3,0,2] [] [] t76004 = true := by
  dsimp only [t76004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115252_ok,t115253_ok,t115254_ok,t115255_ok]
  decide +kernel
def t76003 : CertTree := (.conflictDup 2 4 4 6)
theorem t76003_ok : checkTreeNode 12 85 10 [4,1,9,6,8,7,0,0,3,0,2] [] [] t76003 = true := by
  decide +kernel
def t76002 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t76002_ok : checkTreeNode 12 85 10 [4,1,0,6,8,7,0,0,3,0,2] [9] [] t76002 = true := by
  decide +kernel
def t76001 : CertTree := (.branch false t115248 [(2,t115249),(5,t115250),(7,t115251)])
theorem t76001_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,8,0,3,9,2] [] [] t76001 = true := by
  dsimp only [t76001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115248_ok,t115249_ok,t115250_ok,t115251_ok]
  decide +kernel
def t76000 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t76000_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,8,9,3,0,2] [] [] t76000 = true := by
  decide +kernel
def t75999 : CertTree := (.branch false t115244 [(2,t115245),(7,t115246),(9,t115247)])
theorem t75999_ok : checkTreeNode 12 85 10 [4,1,0,6,7,9,8,0,3,0,2] [] [] t75999 = true := by
  dsimp only [t75999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115244_ok,t115245_ok,t115246_ok,t115247_ok]
  decide +kernel
def t75998 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t75998_ok : checkTreeNode 12 85 10 [4,1,9,6,7,0,8,0,3,0,2] [] [] t75998 = true := by
  decide +kernel
def t75997 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75997_ok : checkTreeNode 12 85 10 [4,1,0,6,7,0,8,0,3,0,2] [9] [] t75997 = true := by
  decide +kernel
def t75996 : CertTree := (.branch false t115240 [(2,t115241),(6,t115242),(7,t115243)])
theorem t75996_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,0,0,3,9,2] [] [] t75996 = true := by
  dsimp only [t75996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115240_ok,t115241_ok,t115242_ok,t115243_ok]
  decide +kernel
def t75995 : CertTree := (.branch false t115236 [(2,t115237),(6,t115238),(9,t115239)])
theorem t75995_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,0,9,3,0,2] [] [] t75995 = true := by
  dsimp only [t75995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115236_ok,t115237_ok,t115238_ok,t115239_ok]
  decide +kernel
def t75994 : CertTree := (.branch false t115232 [(2,t115233),(7,t115234),(9,t115235)])
theorem t75994_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,9,0,3,0,2] [] [] t75994 = true := by
  dsimp only [t75994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115232_ok,t115233_ok,t115234_ok,t115235_ok]
  decide +kernel
def t75993 : CertTree := (.conflictDup 2 4 4 6)
theorem t75993_ok : checkTreeNode 12 85 10 [4,1,9,6,7,8,0,0,3,0,2] [] [] t75993 = true := by
  decide +kernel
def t75992 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t75992_ok : checkTreeNode 12 85 10 [4,1,0,6,7,8,0,0,3,0,2] [9] [] t75992 = true := by
  decide +kernel
def t41020 : CertTree := (.branch false t76027 [(2,t76028),(4,t76029),(5,t76030),(7,t76031)])
theorem t41020_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,0,3,8,2] [] [] t41020 = true := by
  dsimp only [t41020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76027_ok,t76028_ok,t76029_ok,t76030_ok,t76031_ok]
  decide +kernel
def t41019 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t41019_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,8,3,0,2] [] [] t41019 = true := by
  decide +kernel
def t41018 : CertTree := (.branch false t76022 [(2,t76023),(4,t76024),(7,t76025),(9,t76026)])
theorem t41018_ok : checkTreeNode 12 85 9 [4,1,0,6,0,8,7,0,3,0,2] [] [] t41018 = true := by
  dsimp only [t41018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76022_ok,t76023_ok,t76024_ok,t76025_ok,t76026_ok]
  decide +kernel
def t41017 : CertTree := (.branch false t76017 [(2,t76018),(5,t76019),(7,t76020),(9,t76021)])
theorem t41017_ok : checkTreeNode 12 85 9 [4,1,0,6,8,0,7,0,3,0,2] [] [] t41017 = true := by
  dsimp only [t41017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76017_ok,t76018_ok,t76019_ok,t76020_ok,t76021_ok]
  decide +kernel
def t41016 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41016_ok : checkTreeNode 12 85 9 [4,1,8,6,0,0,7,0,3,0,2] [] [] t41016 = true := by
  decide +kernel
def t41015 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41015_ok : checkTreeNode 12 85 9 [4,1,0,6,0,0,7,0,3,0,2] [8] [] t41015 = true := by
  decide +kernel
def t41014 : CertTree := (.branch false t76012 [(2,t76013),(4,t76014),(6,t76015),(7,t76016)])
theorem t41014_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,0,3,8,2] [] [] t41014 = true := by
  dsimp only [t41014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76012_ok,t76013_ok,t76014_ok,t76015_ok,t76016_ok]
  decide +kernel
def t41013 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t41013_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,8,3,0,2] [] [] t41013 = true := by
  decide +kernel
def t41012 : CertTree := (.branch false t76007 [(2,t76008),(4,t76009),(7,t76010),(9,t76011)])
theorem t41012_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,8,0,3,0,2] [] [] t41012 = true := by
  dsimp only [t41012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76007_ok,t76008_ok,t76009_ok,t76010_ok,t76011_ok]
  decide +kernel
def t41011 : CertTree := (.branch false t76002 [(2,t76003),(6,t76004),(7,t76005),(9,t76006)])
theorem t41011_ok : checkTreeNode 12 85 9 [4,1,0,6,8,7,0,0,3,0,2] [] [] t41011 = true := by
  dsimp only [t41011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76002_ok,t76003_ok,t76004_ok,t76005_ok,t76006_ok]
  decide +kernel
def t41010 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41010_ok : checkTreeNode 12 85 9 [4,1,8,6,0,7,0,0,3,0,2] [] [] t41010 = true := by
  decide +kernel
def t41009 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41009_ok : checkTreeNode 12 85 9 [4,1,0,6,0,7,0,0,3,0,2] [8] [] t41009 = true := by
  decide +kernel
def t41008 : CertTree := (.conflictDup 3 5 8 11)
theorem t41008_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,0,3,8,2] [] [] t41008 = true := by
  decide +kernel
def t41007 : CertTree := (.dual 40 [(2,p 0x172d4916a4174c831439882c518828c2),(1,p 0x172d4916a41344731431882c418820c2),(3,p 0x172d4916a4133c6314318824418818c2)] [])
theorem t41007_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,8,3,0,2] [] [] t41007 = true := by
  decide +kernel
def t41006 : CertTree := (.branch false t75997 [(2,t75998),(5,t75999),(7,t76000),(9,t76001)])
theorem t41006_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,8,0,3,0,2] [] [] t41006 = true := by
  dsimp only [t41006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75997_ok,t75998_ok,t75999_ok,t76000_ok,t76001_ok]
  decide +kernel
def t41005 : CertTree := (.branch false t75992 [(2,t75993),(6,t75994),(7,t75995),(9,t75996)])
theorem t41005_ok : checkTreeNode 12 85 9 [4,1,0,6,7,8,0,0,3,0,2] [] [] t41005 = true := by
  dsimp only [t41005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75992_ok,t75993_ok,t75994_ok,t75995_ok,t75996_ok]
  decide +kernel
def t41004 : CertTree := (.conflictDup 0 3 3 5)
theorem t41004_ok : checkTreeNode 12 85 9 [4,1,8,6,7,0,0,0,3,0,2] [] [] t41004 = true := by
  decide +kernel
def t41003 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t41003_ok : checkTreeNode 12 85 9 [4,1,0,6,7,0,0,0,3,0,2] [8] [] t41003 = true := by
  decide +kernel
def t20145 : CertTree := (.dual 10002 [(1667,p 0xba679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t20145_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,0,3,7,2] [] [] t20145 = true := by
  decide +kernel
def t20144 : CertTree := (.dual 10003 [(278,p 0x2e5a922d482e9a239482c518828c2),(278,p 0x2e5a922d482a9a239482c518828c2),(833,p 0x2e5a922d482689a314824418820c2),(833,p 0x294a1a294a)] [])
theorem t20144_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,7,3,0,2] [] [] t20144 = true := by
  decide +kernel
def t20143 : CertTree := (.branch false t41015 [(2,t41016),(4,t41017),(5,t41018),(7,t41019),(9,t41020)])
theorem t20143_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,7,0,3,0,2] [] [] t20143 = true := by
  dsimp only [t20143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41015_ok,t41016_ok,t41017_ok,t41018_ok,t41019_ok,t41020_ok]
  decide +kernel
def t20142 : CertTree := (.branch false t41009 [(2,t41010),(4,t41011),(6,t41012),(7,t41013),(9,t41014)])
theorem t20142_ok : checkTreeNode 12 85 8 [4,1,0,6,0,7,0,0,3,0,2] [] [] t20142 = true := by
  dsimp only [t20142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41009_ok,t41010_ok,t41011_ok,t41012_ok,t41013_ok,t41014_ok]
  decide +kernel
def t20141 : CertTree := (.branch false t41003 [(2,t41004),(5,t41005),(6,t41006),(7,t41007),(9,t41008)])
theorem t20141_ok : checkTreeNode 12 85 8 [4,1,0,6,7,0,0,0,3,0,2] [] [] t20141 = true := by
  dsimp only [t20141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41003_ok,t41004_ok,t41005_ok,t41006_ok,t41007_ok,t41008_ok]
  decide +kernel
def t20140 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t20140_ok : checkTreeNode 12 85 8 [4,1,7,6,0,0,0,0,3,0,2] [] [] t20140 = true := by
  decide +kernel
def t20139 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t20139_ok : checkTreeNode 12 85 8 [4,1,0,6,0,0,0,0,3,0,2] [7] [] t20139 = true := by
  decide +kernel
def t9161 : CertTree := (.branch false t20139 [(2,t20140),(4,t20141),(5,t20142),(6,t20143),(7,t20144),(9,t20145)])
theorem t9161_ok : checkTreeNode 12 85 7 [4,1,0,6,0,0,0,0,3,0,2] [] [] t9161 = true := by
  dsimp only [t9161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20139_ok,t20140_ok,t20141_ok,t20142_ok,t20143_ok,t20144_ok,t20145_ok]
  decide +kernel
end Pure12L85
