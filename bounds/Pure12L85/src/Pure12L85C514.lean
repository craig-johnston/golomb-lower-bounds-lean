import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208571 : CertTree := (.conflictDup 4 7 8 10)
theorem t208571_ok : checkTreeNode 12 85 16 [1,4,12,14,9,11,2,6,15,7,3] [] [] t208571 = true := by
  decide +kernel
def t208570 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208570_ok : checkTreeNode 12 85 16 [1,4,12,14,9,11,2,6,0,7,3] [15] [] t208570 = true := by
  decide +kernel
def t202649 : CertTree := (.conflictDup 4 6 7 9)
theorem t202649_ok : checkTreeNode 12 85 15 [1,4,12,0,9,11,2,6,14,7,3] [] [] t202649 = true := by
  decide +kernel
def t202648 : CertTree := (.branch false t208570 [(8,t208571)])
theorem t202648_ok : checkTreeNode 12 85 15 [1,4,12,14,9,11,2,6,0,7,3] [] [] t202648 = true := by
  dsimp only [t202648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208570_ok,t208571_ok]
  decide +kernel
def t202647 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202647_ok : checkTreeNode 12 85 15 [1,4,12,0,9,11,2,6,0,7,3] [14] [] t202647 = true := by
  decide +kernel
def t202646 : CertTree := (.conflictDup 4 7 8 11)
theorem t202646_ok : checkTreeNode 12 85 15 [1,4,12,11,9,13,2,6,14,7,3] [] [] t202646 = true := by
  decide +kernel
def t202645 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t202645_ok : checkTreeNode 12 85 15 [1,4,12,11,9,13,2,6,0,7,3] [14] [] t202645 = true := by
  decide +kernel
def t202644 : CertTree := (.conflictDup 2 4 8 10)
theorem t202644_ok : checkTreeNode 12 85 15 [1,4,12,9,0,11,2,6,14,7,3] [] [] t202644 = true := by
  decide +kernel
def t202643 : CertTree := (.conflictDup 1 4 4 6)
theorem t202643_ok : checkTreeNode 12 85 15 [1,4,12,9,14,11,2,6,0,7,3] [] [] t202643 = true := by
  decide +kernel
def t202642 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202642_ok : checkTreeNode 12 85 15 [1,4,12,9,0,11,2,6,0,7,3] [14] [] t202642 = true := by
  decide +kernel
def t189230 : CertTree := (.branch false t202647 [(3,t202648),(8,t202649)])
theorem t189230_ok : checkTreeNode 12 85 14 [1,4,12,0,9,11,2,6,0,7,3] [] [] t189230 = true := by
  dsimp only [t189230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202647_ok,t202648_ok,t202649_ok]
  decide +kernel
def t189229 : CertTree := (.conflictDup 2 4 8 11)
theorem t189229_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,2,6,13,7,3] [] [] t189229 = true := by
  decide +kernel
def t189228 : CertTree := (.branch false t202645 [(8,t202646)])
theorem t189228_ok : checkTreeNode 12 85 14 [1,4,12,11,9,13,2,6,0,7,3] [] [] t189228 = true := by
  dsimp only [t189228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202645_ok,t202646_ok]
  decide +kernel
def t189227 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189227_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,2,6,0,7,3] [13] [] t189227 = true := by
  decide +kernel
def t189226 : CertTree := (.conflictDup 2 4 8 11)
theorem t189226_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,2,6,13,7,3] [] [] t189226 = true := by
  decide +kernel
def t189225 : CertTree := (.conflictDup 3 5 5 8)
theorem t189225_ok : checkTreeNode 12 85 14 [1,4,11,12,9,13,2,6,0,7,3] [] [] t189225 = true := by
  decide +kernel
def t189224 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189224_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,2,6,0,7,3] [13] [] t189224 = true := by
  decide +kernel
def t189223 : CertTree := (.branch false t202642 [(4,t202643),(8,t202644)])
theorem t189223_ok : checkTreeNode 12 85 14 [1,4,12,9,0,11,2,6,0,7,3] [] [] t189223 = true := by
  dsimp only [t189223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202642_ok,t202643_ok,t202644_ok]
  decide +kernel
def t189222 : CertTree := (.conflictDup 3 5 8 10)
theorem t189222_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,2,6,13,7,3] [] [] t189222 = true := by
  decide +kernel
def t189221 : CertTree := (.conflictDup 2 4 5 8)
theorem t189221_ok : checkTreeNode 12 85 14 [1,4,12,9,11,13,2,6,0,7,3] [] [] t189221 = true := by
  decide +kernel
def t189220 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189220_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,2,6,0,7,3] [13] [] t189220 = true := by
  decide +kernel
def t189219 : CertTree := (.conflictDup 2 4 8 10)
theorem t189219_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,2,6,13,7,3] [] [] t189219 = true := by
  decide +kernel
def t189218 : CertTree := (.conflictDup 3 5 5 8)
theorem t189218_ok : checkTreeNode 12 85 14 [1,4,11,9,12,13,2,6,0,7,3] [] [] t189218 = true := by
  decide +kernel
def t189217 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189217_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,2,6,0,7,3] [13] [] t189217 = true := by
  decide +kernel
def t162726 : CertTree := (.conflictDup 4 7 8 11)
theorem t162726_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,2,6,12,7,3] [] [] t162726 = true := by
  decide +kernel
def t162725 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c418820c2),(3,p 0x18c6)] [])
theorem t162725_ok : checkTreeNode 12 85 13 [1,4,0,12,9,11,2,6,0,7,3] [] [] t162725 = true := by
  decide +kernel
def t162724 : CertTree := (.advance 5 7 t189230)
theorem t162724_ok : checkTreeNode 12 85 13 [1,4,12,0,9,11,2,6,0,7,3] [] [] t162724 = true := by
  dsimp only [t162724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189230_ok]
  decide +kernel
def t162723 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t162723_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,2,6,0,7,3] [12] [] t162723 = true := by
  decide +kernel
def t162722 : CertTree := (.conflictDup 3 5 6 9)
theorem t162722_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,2,6,12,7,3] [] [] t162722 = true := by
  decide +kernel
def t162721 : CertTree := (.conflictDup 3 5 5 8)
theorem t162721_ok : checkTreeNode 12 85 13 [1,4,0,11,9,12,2,6,0,7,3] [] [] t162721 = true := by
  decide +kernel
def t162720 : CertTree := (.branch false t189227 [(5,t189228),(8,t189229)])
theorem t162720_ok : checkTreeNode 12 85 13 [1,4,12,11,9,0,2,6,0,7,3] [] [] t162720 = true := by
  dsimp only [t162720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189227_ok,t189228_ok,t189229_ok]
  decide +kernel
def t162719 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162719_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,2,6,0,7,3] [12] [] t162719 = true := by
  decide +kernel
def t162718 : CertTree := (.dual 10001 [(833,p 0x44831468a41842082102),(834,p 0x22398a2c520c2104)] [])
theorem t162718_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,2,6,12,7,3] [] [] t162718 = true := by
  decide +kernel
def t162717 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t162717_ok : checkTreeNode 12 85 13 [1,4,11,0,9,12,2,6,0,7,3] [] [] t162717 = true := by
  decide +kernel
def t162716 : CertTree := (.branch false t189224 [(5,t189225),(8,t189226)])
theorem t162716_ok : checkTreeNode 12 85 13 [1,4,11,12,9,0,2,6,0,7,3] [] [] t162716 = true := by
  dsimp only [t162716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189224_ok,t189225_ok,t189226_ok]
  decide +kernel
def t162715 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162715_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,2,6,0,7,3] [12] [] t162715 = true := by
  decide +kernel
def t162714 : CertTree := (.conflictDup 5 8 8 10)
theorem t162714_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,2,6,12,7,3] [] [] t162714 = true := by
  decide +kernel
def t162713 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c418820c2),(3,p 0x18c6)] [])
theorem t162713_ok : checkTreeNode 12 85 13 [1,4,0,9,12,11,2,6,0,7,3] [] [] t162713 = true := by
  decide +kernel
def t162712 : CertTree := (.advance 5 7 t189223)
theorem t162712_ok : checkTreeNode 12 85 13 [1,4,12,9,0,11,2,6,0,7,3] [] [] t162712 = true := by
  dsimp only [t162712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189223_ok]
  decide +kernel
def t162711 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162711_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,2,6,0,7,3] [12] [] t162711 = true := by
  decide +kernel
def t162710 : CertTree := (.conflictDup 3 5 6 9)
theorem t162710_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,2,6,12,7,3] [] [] t162710 = true := by
  decide +kernel
def t162709 : CertTree := (.conflictDup 3 5 5 8)
theorem t162709_ok : checkTreeNode 12 85 13 [1,4,0,9,11,12,2,6,0,7,3] [] [] t162709 = true := by
  decide +kernel
def t162708 : CertTree := (.branch false t189220 [(5,t189221),(8,t189222)])
theorem t162708_ok : checkTreeNode 12 85 13 [1,4,12,9,11,0,2,6,0,7,3] [] [] t162708 = true := by
  dsimp only [t162708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189220_ok,t189221_ok,t189222_ok]
  decide +kernel
def t162707 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162707_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,2,6,0,7,3] [12] [] t162707 = true := by
  decide +kernel
def t162706 : CertTree := (.conflictDup 0 4 7 10)
theorem t162706_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,2,6,12,7,3] [] [] t162706 = true := by
  decide +kernel
def t162705 : CertTree := (.conflictDup 2 4 5 8)
theorem t162705_ok : checkTreeNode 12 85 13 [1,4,11,9,0,12,2,6,0,7,3] [] [] t162705 = true := by
  decide +kernel
def t162704 : CertTree := (.branch false t189217 [(5,t189218),(8,t189219)])
theorem t162704_ok : checkTreeNode 12 85 13 [1,4,11,9,12,0,2,6,0,7,3] [] [] t162704 = true := by
  dsimp only [t162704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189217_ok,t189218_ok,t189219_ok]
  decide +kernel
def t162703 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t162703_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,2,6,0,7,3] [12] [] t162703 = true := by
  decide +kernel
def t124756 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t124756_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,2,6,11,7,3] [] [] t124756 = true := by
  decide +kernel
def t124755 : CertTree := (.branch false t162723 [(2,t162724),(3,t162725),(8,t162726)])
theorem t124755_ok : checkTreeNode 12 85 12 [1,4,0,0,9,11,2,6,0,7,3] [] [] t124755 = true := by
  dsimp only [t124755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162723_ok,t162724_ok,t162725_ok,t162726_ok]
  decide +kernel
def t124754 : CertTree := (.branch false t162719 [(2,t162720),(5,t162721),(8,t162722)])
theorem t124754_ok : checkTreeNode 12 85 12 [1,4,0,11,9,0,2,6,0,7,3] [] [] t124754 = true := by
  dsimp only [t124754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162719_ok,t162720_ok,t162721_ok,t162722_ok]
  decide +kernel
def t124753 : CertTree := (.branch false t162715 [(3,t162716),(5,t162717),(8,t162718)])
theorem t124753_ok : checkTreeNode 12 85 12 [1,4,11,0,9,0,2,6,0,7,3] [] [] t124753 = true := by
  dsimp only [t124753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162715_ok,t162716_ok,t162717_ok,t162718_ok]
  decide +kernel
def t124752 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124752_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,2,6,0,7,3] [11] [] t124752 = true := by
  decide +kernel
def t124751 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t124751_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,2,6,11,7,3] [] [] t124751 = true := by
  decide +kernel
def t124750 : CertTree := (.branch false t162711 [(2,t162712),(4,t162713),(8,t162714)])
theorem t124750_ok : checkTreeNode 12 85 12 [1,4,0,9,0,11,2,6,0,7,3] [] [] t124750 = true := by
  dsimp only [t124750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162711_ok,t162712_ok,t162713_ok,t162714_ok]
  decide +kernel
def t124749 : CertTree := (.branch false t162707 [(2,t162708),(5,t162709),(8,t162710)])
theorem t124749_ok : checkTreeNode 12 85 12 [1,4,0,9,11,0,2,6,0,7,3] [] [] t124749 = true := by
  dsimp only [t124749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162707_ok,t162708_ok,t162709_ok,t162710_ok]
  decide +kernel
def t124748 : CertTree := (.branch false t162703 [(4,t162704),(5,t162705),(8,t162706)])
theorem t124748_ok : checkTreeNode 12 85 12 [1,4,11,9,0,0,2,6,0,7,3] [] [] t124748 = true := by
  dsimp only [t124748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162703_ok,t162704_ok,t162705_ok,t162706_ok]
  decide +kernel
def t124747 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124747_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,2,6,0,7,3] [11] [] t124747 = true := by
  decide +kernel
def t87835 : CertTree := (.branch false t124752 [(2,t124753),(3,t124754),(5,t124755),(8,t124756)])
theorem t87835_ok : checkTreeNode 12 85 11 [1,4,0,0,9,0,2,6,0,7,3] [] [] t87835 = true := by
  dsimp only [t87835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124752_ok,t124753_ok,t124754_ok,t124755_ok,t124756_ok]
  decide +kernel
def t87834 : CertTree := (.branch false t124747 [(2,t124748),(4,t124749),(5,t124750),(8,t124751)])
theorem t87834_ok : checkTreeNode 12 85 11 [1,4,0,9,0,0,2,6,0,7,3] [] [] t87834 = true := by
  dsimp only [t87834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124747_ok,t124748_ok,t124749_ok,t124750_ok,t124751_ok]
  decide +kernel
def t87833 : CertTree := (.dual 16 [(1,p 0x990628f2c518828c2),(1,p 0x990628b2c418820c2)] [])
theorem t87833_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,2,6,10,9,3] [] [] t87833 = true := by
  decide +kernel
def t87832 : CertTree := (.conflictDup 5 7 9 11)
theorem t87832_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,2,6,0,9,3] [] [] t87832 = true := by
  decide +kernel
def t87831 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t87831_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,2,6,0,9,3] [] [] t87831 = true := by
  decide +kernel
def t87830 : CertTree := (.dual 11 [(1,p 0x5cb4a05a4e4c831478a41852082902),(1,p 0x1294873182108)] [])
theorem t87830_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,2,6,0,9,3] [] [] t87830 = true := by
  decide +kernel
def t87829 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87829_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,2,6,0,9,3] [10] [] t87829 = true := by
  decide +kernel
def t87828 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87828_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,2,6,10,9,3] [] [] t87828 = true := by
  decide +kernel
def t87827 : CertTree := (.conflictDup 5 7 9 11)
theorem t87827_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,2,6,0,9,3] [] [] t87827 = true := by
  decide +kernel
def t87826 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t87826_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,2,6,0,9,3] [] [] t87826 = true := by
  decide +kernel
def t87825 : CertTree := (.dual 11 [(1,p 0x5cb4a05a4e4d11ca40a51852882942),(1,p 0x25291e294a)] [])
theorem t87825_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,2,6,0,9,3] [] [] t87825 = true := by
  decide +kernel
def t87824 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87824_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,2,6,0,9,3] [10] [] t87824 = true := by
  decide +kernel
def t51888 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t51888_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,2,6,9,7,3] [] [] t51888 = true := by
  decide +kernel
def t51887 : CertTree := (.dual 1 [(1,p 0x94a459218c6)] [])
theorem t51887_ok : checkTreeNode 12 85 10 [1,4,0,0,0,9,2,6,0,7,3] [] [] t51887 = true := by
  decide +kernel
def t51886 : CertTree := (.advance 9 11 t87835)
theorem t51886_ok : checkTreeNode 12 85 10 [1,4,0,0,9,0,2,6,0,7,3] [] [] t51886 = true := by
  dsimp only [t51886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87835_ok]
  decide +kernel
def t51885 : CertTree := (.advance 9 11 t87834)
theorem t51885_ok : checkTreeNode 12 85 10 [1,4,0,9,0,0,2,6,0,7,3] [] [] t51885 = true := by
  dsimp only [t51885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87834_ok]
  decide +kernel
def t51884 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t51884_ok : checkTreeNode 12 85 10 [1,4,9,0,0,0,2,6,0,7,3] [] [] t51884 = true := by
  decide +kernel
def t51883 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t51883_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,2,6,0,7,3] [9] [] t51883 = true := by
  decide +kernel
def t51882 : CertTree := (.branch false t87829 [(2,t87830),(3,t87831),(5,t87832),(8,t87833)])
theorem t51882_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,6,0,9,3] [] [] t51882 = true := by
  dsimp only [t51882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87829_ok,t87830_ok,t87831_ok,t87832_ok,t87833_ok]
  decide +kernel
def t51881 : CertTree := (.dual 10001 [(417,p 0x172d4916a40b51c990628f34518828c2),(833,p 0x172d4916a40b51c990628b2c418820c2)] [])
theorem t51881_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,6,9,0,3] [] [] t51881 = true := by
  decide +kernel
def t51880 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(351,p 0x2eb92940b1c318818c2),(702,p 0xb92948b1c318818c2)] [])
theorem t51880_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,2,6,0,0,3] [] [] t51880 = true := by
  decide +kernel
def t51879 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t51879_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,2,6,0,0,3] [] [] t51879 = true := by
  decide +kernel
def t51878 : CertTree := (.dual 41 [(4,p 0x175cb4a05a4e4c831478a41852082902),(1,p 0x2e4a524473142108)] [])
theorem t51878_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,2,6,0,0,3] [] [] t51878 = true := by
  decide +kernel
def t51877 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t51877_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,6,0,0,3] [9] [] t51877 = true := by
  decide +kernel
def t51876 : CertTree := (.branch false t87824 [(2,t87825),(4,t87826),(5,t87827),(8,t87828)])
theorem t51876_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,6,0,9,3] [] [] t51876 = true := by
  dsimp only [t51876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87824_ok,t87825_ok,t87826_ok,t87827_ok,t87828_ok]
  decide +kernel
def t51875 : CertTree := (.dual 10001 [(641,p 0x172d4916a40b51c9a2394834518828c2),(513,p 0x172d4916a40b51c99e29482c418820c2),(384,p 0x2d4a1a294a)] [])
theorem t51875_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,6,9,0,3] [] [] t51875 = true := by
  decide +kernel
def t51874 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e29262241482c518828c2),(2,p 0xa52818c6)] [])
theorem t51874_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,2,6,0,0,3] [] [] t51874 = true := by
  decide +kernel
def t51873 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t51873_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,2,6,0,0,3] [] [] t51873 = true := by
  decide +kernel
def t51872 : CertTree := (.dual 9999 [(833,p 0x175cb4a05a4e4d11ca40a51852882942),(834,p 0x174c94a08962948)] [])
theorem t51872_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,2,6,0,0,3] [] [] t51872 = true := by
  decide +kernel
def t51871 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t51871_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,2,6,0,0,3] [9] [] t51871 = true := by
  decide +kernel
def t27279 : CertTree := (.branch false t51883 [(2,t51884),(3,t51885),(4,t51886),(5,t51887),(8,t51888)])
theorem t27279_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,6,0,7,3] [] [] t27279 = true := by
  dsimp only [t27279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51883_ok,t51884_ok,t51885_ok,t51886_ok,t51887_ok,t51888_ok]
  decide +kernel
def t27278 : CertTree := (.branch false t51877 [(2,t51878),(3,t51879),(5,t51880),(8,t51881),(9,t51882)])
theorem t27278_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,6,0,0,3] [] [] t27278 = true := by
  dsimp only [t27278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51877_ok,t51878_ok,t51879_ok,t51880_ok,t51881_ok,t51882_ok]
  decide +kernel
def t27277 : CertTree := (.branch false t51871 [(2,t51872),(4,t51873),(5,t51874),(8,t51875),(9,t51876)])
theorem t27277_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,2,6,0,0,3] [] [] t27277 = true := by
  dsimp only [t27277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51871_ok,t51872_ok,t51873_ok,t51874_ok,t51875_ok,t51876_ok]
  decide +kernel
def t13657 : CertTree := (.advance 6 8 t27279)
theorem t13657_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,6,0,7,3] [] [] t13657 = true := by
  dsimp only [t13657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27279_ok]
  decide +kernel
def t13656 : CertTree := (.dual 10002 [(194,p 0x2e5a922d4816a39544f34518828c2),(387,p 0x2e5a922d4816a39344f34518828c2),(193,p 0x2e5a922d4816a39344f2c418820c2),(32,p 0x2e5a922d4816a39134b2c418820c2),(194,p 0x2e5a922d4816a39134b24418820c2),(452,p 0xb96a48f34b1c318818c2)] [])
theorem t13656_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,6,7,0,3] [] [] t13656 = true := by
  decide +kernel
def t13655 : CertTree := (.dual 9 [(1,p 0x2eb96940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0xa5282108)] [])
theorem t13655_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,2,6,0,0,3] [] [] t13655 = true := by
  decide +kernel
def t13654 : CertTree := (.advance 6 8 t27278)
theorem t13654_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,2,6,0,0,3] [] [] t13654 = true := by
  dsimp only [t13654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27278_ok]
  decide +kernel
def t13653 : CertTree := (.advance 6 8 t27277)
theorem t13653_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,2,6,0,0,3] [] [] t13653 = true := by
  dsimp only [t13653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27277_ok]
  decide +kernel
def t13652 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c9a278c41852082902),(357,p 0x2eb96940b49c89e58a41852082902),(357,p 0x2eb92940949c89e58841842082102),(1429,p 0x5c94a47962108)] [])
theorem t13652_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,2,6,0,0,3] [] [] t13652 = true := by
  decide +kernel
def t13651 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t13651_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,6,0,0,3] [7] [] t13651 = true := by
  decide +kernel
def t6157 : CertTree := (.branch false t13651 [(2,t13652),(3,t13653),(4,t13654),(5,t13655),(8,t13656),(9,t13657)])
theorem t6157_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,2,6,0,0,3] [] [] t6157 = true := by
  dsimp only [t6157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13651_ok,t13652_ok,t13653_ok,t13654_ok,t13655_ok,t13656_ok,t13657_ok]
  decide +kernel
end Pure12L85
