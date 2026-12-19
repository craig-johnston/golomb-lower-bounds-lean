import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t171317 : CertTree := (.conflictDup 5 7 7 9)
theorem t171317_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,5,9,7,6] [] [] t171317 = true := by
  decide +kernel
def t171316 : CertTree := (.conflictDup 2 4 8 10)
theorem t171316_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,5,9,7,6] [] [] t171316 = true := by
  decide +kernel
def t171315 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171315_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,5,9,7,6] [11] [] t171315 = true := by
  decide +kernel
def t171314 : CertTree := (.conflictDup 3 7 7 10)
theorem t171314_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,5,11,7,6] [] [] t171314 = true := by
  decide +kernel
def t171313 : CertTree := (.conflictDup 2 4 8 10)
theorem t171313_ok : checkTreeNode 11 72 12 [3,1,11,2,8,9,5,0,7,6] [] [] t171313 = true := by
  decide +kernel
def t171312 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171312_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,5,0,7,6] [11] [] t171312 = true := by
  decide +kernel
def t135713 : CertTree := (.branch false t171315 [(2,t171316),(5,t171317)])
theorem t135713_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,5,9,7,6] [] [] t135713 = true := by
  dsimp only [t135713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171315_ok,t171316_ok,t171317_ok]
  decide +kernel
def t135712 : CertTree := (.branch false t171312 [(2,t171313),(7,t171314)])
theorem t135712_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,5,0,7,6] [] [] t135712 = true := by
  dsimp only [t135712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171312_ok,t171313_ok,t171314_ok]
  decide +kernel
def t135711 : CertTree := (.conflictDup 3 6 7 10)
theorem t135711_ok : checkTreeNode 11 72 11 [3,1,0,2,9,10,5,7,8,6] [] [] t135711 = true := by
  decide +kernel
def t135710 : CertTree := (.conflictDup 0 3 8 10)
theorem t135710_ok : checkTreeNode 11 72 11 [3,1,10,2,9,0,5,7,8,6] [] [] t135710 = true := by
  decide +kernel
def t135709 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135709_ok : checkTreeNode 11 72 11 [3,1,0,2,9,0,5,7,8,6] [10] [] t135709 = true := by
  decide +kernel
def t135708 : CertTree := (.conflictDup 3 6 7 9)
theorem t135708_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,5,10,8,6] [] [] t135708 = true := by
  decide +kernel
def t135707 : CertTree := (.conflictDup 0 3 8 10)
theorem t135707_ok : checkTreeNode 11 72 11 [3,1,10,2,9,7,5,0,8,6] [] [] t135707 = true := by
  decide +kernel
def t135706 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135706_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,5,0,8,6] [10] [] t135706 = true := by
  decide +kernel
def t135705 : CertTree := (.conflictDup 4 6 7 9)
theorem t135705_ok : checkTreeNode 11 72 11 [3,1,0,2,10,5,9,8,7,6] [] [] t135705 = true := by
  decide +kernel
def t135704 : CertTree := (.conflictDup 1 4 8 10)
theorem t135704_ok : checkTreeNode 11 72 11 [3,1,10,2,0,5,9,8,7,6] [] [] t135704 = true := by
  decide +kernel
def t135703 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135703_ok : checkTreeNode 11 72 11 [3,1,0,2,0,5,9,8,7,6] [10] [] t135703 = true := by
  decide +kernel
def t135702 : CertTree := (.conflictDup 5 7 7 9)
theorem t135702_ok : checkTreeNode 11 72 11 [3,1,0,2,9,5,10,8,7,6] [] [] t135702 = true := by
  decide +kernel
def t135701 : CertTree := (.conflictDup 1 4 8 10)
theorem t135701_ok : checkTreeNode 11 72 11 [3,1,10,2,9,5,0,8,7,6] [] [] t135701 = true := by
  decide +kernel
def t135700 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135700_ok : checkTreeNode 11 72 11 [3,1,0,2,9,5,0,8,7,6] [10] [] t135700 = true := by
  decide +kernel
def t135699 : CertTree := (.conflictDup 3 6 7 9)
theorem t135699_ok : checkTreeNode 11 72 11 [3,1,0,2,10,5,7,9,8,6] [] [] t135699 = true := by
  decide +kernel
def t135698 : CertTree := (.conflictDup 0 3 8 10)
theorem t135698_ok : checkTreeNode 11 72 11 [3,1,10,2,0,5,7,9,8,6] [] [] t135698 = true := by
  decide +kernel
def t135697 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135697_ok : checkTreeNode 11 72 11 [3,1,0,2,0,5,7,9,8,6] [10] [] t135697 = true := by
  decide +kernel
def t96802 : CertTree := (.advance 3 5 t135713)
theorem t96802_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,5,9,7,6] [] [] t96802 = true := by
  dsimp only [t96802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135713_ok]
  decide +kernel
def t96801 : CertTree := (.advance 3 5 t135712)
theorem t96801_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,5,0,7,6] [] [] t96801 = true := by
  dsimp only [t96801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135712_ok]
  decide +kernel
def t96800 : CertTree := (.conflictDup 0 3 8 10)
theorem t96800_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,5,0,7,6] [] [] t96800 = true := by
  decide +kernel
def t96799 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t96799_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,5,0,7,6] [9] [] t96799 = true := by
  decide +kernel
def t96798 : CertTree := (.conflictDup 5 7 8 10)
theorem t96798_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,5,7,8,6] [] [] t96798 = true := by
  decide +kernel
def t96797 : CertTree := (.branch false t135709 [(2,t135710),(5,t135711)])
theorem t96797_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,5,7,8,6] [] [] t96797 = true := by
  dsimp only [t96797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135709_ok,t135710_ok,t135711_ok]
  decide +kernel
def t96796 : CertTree := (.conflictDup 0 4 7 9)
theorem t96796_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,5,7,8,6] [] [] t96796 = true := by
  decide +kernel
def t96795 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96795_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,5,7,8,6] [9] [] t96795 = true := by
  decide +kernel
def t96794 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t96794_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,5,7,9,6] [] [] t96794 = true := by
  decide +kernel
def t96793 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t96793_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,5,7,0,6] [] [] t96793 = true := by
  decide +kernel
def t96792 : CertTree := (.conflictDup 1 4 6 8)
theorem t96792_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,5,7,0,6] [] [] t96792 = true := by
  decide +kernel
def t96791 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96791_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,5,7,0,6] [9] [] t96791 = true := by
  decide +kernel
def t96790 : CertTree := (.conflictDup 6 8 8 10)
theorem t96790_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,5,9,8,6] [] [] t96790 = true := by
  decide +kernel
def t96789 : CertTree := (.branch false t135706 [(2,t135707),(7,t135708)])
theorem t96789_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,5,0,8,6] [] [] t96789 = true := by
  dsimp only [t96789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135706_ok,t135707_ok,t135708_ok]
  decide +kernel
def t96788 : CertTree := (.conflictDup 1 4 5 7)
theorem t96788_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,5,0,8,6] [] [] t96788 = true := by
  decide +kernel
def t96787 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t96787_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,5,0,8,6] [9] [] t96787 = true := by
  decide +kernel
def t96786 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t96786_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,5,8,9,6] [] [] t96786 = true := by
  decide +kernel
def t96785 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t96785_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,5,8,0,6] [] [] t96785 = true := by
  decide +kernel
def t96784 : CertTree := (.conflictDup 0 3 6 8)
theorem t96784_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,5,8,0,6] [] [] t96784 = true := by
  decide +kernel
def t96783 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96783_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,5,8,0,6] [9] [] t96783 = true := by
  decide +kernel
def t96782 : CertTree := (.branch false t135703 [(2,t135704),(4,t135705)])
theorem t96782_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,9,8,7,6] [] [] t96782 = true := by
  dsimp only [t96782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135703_ok,t135704_ok,t135705_ok]
  decide +kernel
def t96781 : CertTree := (.branch false t135700 [(2,t135701),(6,t135702)])
theorem t96781_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,0,8,7,6] [] [] t96781 = true := by
  dsimp only [t96781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135700_ok,t135701_ok,t135702_ok]
  decide +kernel
def t96780 : CertTree := (.conflictDup 0 3 8 10)
theorem t96780_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,0,8,7,6] [] [] t96780 = true := by
  decide +kernel
def t96779 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96779_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,0,8,7,6] [9] [] t96779 = true := by
  decide +kernel
def t96778 : CertTree := (.conflictDup 5 7 8 10)
theorem t96778_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,9,7,8,6] [] [] t96778 = true := by
  decide +kernel
def t96777 : CertTree := (.conflictDup 4 6 8 10)
theorem t96777_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,0,7,8,6] [] [] t96777 = true := by
  decide +kernel
def t96776 : CertTree := (.conflictDup 0 4 7 9)
theorem t96776_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,0,7,8,6] [] [] t96776 = true := by
  decide +kernel
def t96775 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96775_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,0,7,8,6] [9] [] t96775 = true := by
  decide +kernel
def t96774 : CertTree := (.conflictDup 6 8 8 10)
theorem t96774_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,8,7,9,6] [] [] t96774 = true := by
  decide +kernel
def t96773 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t96773_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,8,7,0,6] [] [] t96773 = true := by
  decide +kernel
def t96772 : CertTree := (.conflictDup 0 4 6 8)
theorem t96772_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,8,7,0,6] [] [] t96772 = true := by
  decide +kernel
def t96771 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96771_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,8,7,0,6] [9] [] t96771 = true := by
  decide +kernel
def t96770 : CertTree := (.branch false t135697 [(2,t135698),(4,t135699)])
theorem t96770_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,7,9,8,6] [] [] t96770 = true := by
  dsimp only [t96770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135697_ok,t135698_ok,t135699_ok]
  decide +kernel
def t96769 : CertTree := (.conflictDup 4 6 8 10)
theorem t96769_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,7,0,8,6] [] [] t96769 = true := by
  decide +kernel
def t96768 : CertTree := (.conflictDup 1 4 5 7)
theorem t96768_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,7,0,8,6] [] [] t96768 = true := by
  decide +kernel
def t96767 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t96767_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,7,0,8,6] [9] [] t96767 = true := by
  decide +kernel
def t96766 : CertTree := (.conflictDup 6 8 8 10)
theorem t96766_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,7,8,9,6] [] [] t96766 = true := by
  decide +kernel
def t96765 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t96765_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,7,8,0,6] [] [] t96765 = true := by
  decide +kernel
def t96764 : CertTree := (.conflictDup 0 4 6 8)
theorem t96764_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,7,8,0,6] [] [] t96764 = true := by
  decide +kernel
def t96763 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96763_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,7,8,0,6] [9] [] t96763 = true := by
  decide +kernel
def t96762 : CertTree := (.conflictDup 5 7 7 9)
theorem t96762_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,9,8,6,7] [] [] t96762 = true := by
  decide +kernel
def t96761 : CertTree := (.conflictDup 4 6 7 9)
theorem t96761_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,0,8,6,7] [] [] t96761 = true := by
  decide +kernel
def t96760 : CertTree := (.conflictDup 0 3 8 10)
theorem t96760_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,0,8,6,7] [] [] t96760 = true := by
  decide +kernel
def t96759 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96759_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,0,8,6,7] [9] [] t96759 = true := by
  decide +kernel
def t96758 : CertTree := (.conflictDup 5 7 8 10)
theorem t96758_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,9,7,6,8] [] [] t96758 = true := by
  decide +kernel
def t96757 : CertTree := (.conflictDup 4 6 8 10)
theorem t96757_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,0,7,6,8] [] [] t96757 = true := by
  decide +kernel
def t96756 : CertTree := (.conflictDup 0 3 7 9)
theorem t96756_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,0,7,6,8] [] [] t96756 = true := by
  decide +kernel
def t96755 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96755_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,0,7,6,8] [9] [] t96755 = true := by
  decide +kernel
def t96754 : CertTree := (.conflictDup 6 8 8 10)
theorem t96754_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,9,6,8,7] [] [] t96754 = true := by
  decide +kernel
def t96753 : CertTree := (.conflictDup 4 6 7 9)
theorem t96753_ok : checkTreeNode 11 72 10 [3,1,0,2,9,5,0,6,8,7] [] [] t96753 = true := by
  decide +kernel
def t96752 : CertTree := (.conflictDup 0 4 8 10)
theorem t96752_ok : checkTreeNode 11 72 10 [3,1,9,2,0,5,0,6,8,7] [] [] t96752 = true := by
  decide +kernel
def t96751 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96751_ok : checkTreeNode 11 72 10 [3,1,0,2,0,5,0,6,8,7] [9] [] t96751 = true := by
  decide +kernel
def t59202 : CertTree := (.conflictDup 6 8 8 10)
theorem t59202_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,5,8,7,6] [] [] t59202 = true := by
  decide +kernel
def t59201 : CertTree := (.conflictDup 5 7 8 10)
theorem t59201_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,5,0,7,6] [] [] t59201 = true := by
  decide +kernel
def t59200 : CertTree := (.branch false t96799 [(2,t96800),(5,t96801),(7,t96802)])
theorem t59200_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,5,0,7,6] [] [] t59200 = true := by
  dsimp only [t59200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96799_ok,t96800_ok,t96801_ok,t96802_ok]
  decide +kernel
def t59199 : CertTree := (.dual 1 [(1,p 0x1a294a)] [])
theorem t59199_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,5,0,7,6] [] [] t59199 = true := by
  decide +kernel
def t59198 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59198_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,5,0,7,6] [8] [] t59198 = true := by
  decide +kernel
def t59197 : CertTree := (.branch false t96795 [(2,t96796),(4,t96797),(5,t96798)])
theorem t59197_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,5,7,8,6] [] [] t59197 = true := by
  dsimp only [t59197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96795_ok,t96796_ok,t96797_ok,t96798_ok]
  decide +kernel
def t59196 : CertTree := (.branch false t96791 [(2,t96792),(4,t96793),(8,t96794)])
theorem t59196_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,5,7,0,6] [] [] t59196 = true := by
  dsimp only [t59196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96791_ok,t96792_ok,t96793_ok,t96794_ok]
  decide +kernel
def t59195 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t59195_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,5,7,0,6] [] [] t59195 = true := by
  decide +kernel
def t59194 : CertTree := (.conflictDup 0 3 6 8)
theorem t59194_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,5,7,0,6] [] [] t59194 = true := by
  decide +kernel
def t59193 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59193_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,5,7,0,6] [8] [] t59193 = true := by
  decide +kernel
def t59192 : CertTree := (.branch false t96787 [(2,t96788),(4,t96789),(7,t96790)])
theorem t59192_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,5,0,8,6] [] [] t59192 = true := by
  dsimp only [t59192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96787_ok,t96788_ok,t96789_ok,t96790_ok]
  decide +kernel
def t59191 : CertTree := (.branch false t96783 [(2,t96784),(4,t96785),(8,t96786)])
theorem t59191_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,5,8,0,6] [] [] t59191 = true := by
  dsimp only [t59191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96783_ok,t96784_ok,t96785_ok,t96786_ok]
  decide +kernel
def t59190 : CertTree := (.dual 5000 [(185,p 0x555290714830941442083c718838c2),(278,p 0x555290712830841442082c518820c2)] [])
theorem t59190_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,5,0,0,6] [] [] t59190 = true := by
  decide +kernel
def t59189 : CertTree := (.conflictDup 0 3 5 7)
theorem t59189_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,5,0,0,6] [] [] t59189 = true := by
  decide +kernel
def t59188 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59188_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,5,0,0,6] [8] [] t59188 = true := by
  decide +kernel
def t59187 : CertTree := (.conflictDup 6 8 8 10)
theorem t59187_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,5,8,6,7] [] [] t59187 = true := by
  decide +kernel
def t59186 : CertTree := (.conflictDup 5 7 8 10)
theorem t59186_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,5,0,6,7] [] [] t59186 = true := by
  decide +kernel
def t59185 : CertTree := (.dual 9 [(1,p 0x2a520e4c831439882c518828c2)] [])
theorem t59185_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,5,0,6,7] [] [] t59185 = true := by
  decide +kernel
def t59184 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t59184_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,5,0,6,7] [] [] t59184 = true := by
  decide +kernel
def t59183 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59183_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,5,0,6,7] [8] [] t59183 = true := by
  decide +kernel
def t59182 : CertTree := (.branch false t96779 [(2,t96780),(4,t96781),(6,t96782)])
theorem t59182_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,8,7,6] [] [] t59182 = true := by
  dsimp only [t59182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96779_ok,t96780_ok,t96781_ok,t96782_ok]
  decide +kernel
def t59181 : CertTree := (.conflictDup 5 7 8 10)
theorem t59181_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,8,0,7,6] [] [] t59181 = true := by
  decide +kernel
def t59180 : CertTree := (.conflictDup 4 6 8 10)
theorem t59180_ok : checkTreeNode 11 72 9 [3,1,0,2,8,5,0,0,7,6] [] [] t59180 = true := by
  decide +kernel
def t59179 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t59179_ok : checkTreeNode 11 72 9 [3,1,8,2,0,5,0,0,7,6] [] [] t59179 = true := by
  decide +kernel
def t59178 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59178_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,0,7,6] [8] [] t59178 = true := by
  decide +kernel
def t59177 : CertTree := (.branch false t96775 [(2,t96776),(4,t96777),(6,t96778)])
theorem t59177_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,7,8,6] [] [] t59177 = true := by
  dsimp only [t59177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96775_ok,t96776_ok,t96777_ok,t96778_ok]
  decide +kernel
def t59176 : CertTree := (.branch false t96771 [(2,t96772),(4,t96773),(8,t96774)])
theorem t59176_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,8,7,0,6] [] [] t59176 = true := by
  dsimp only [t59176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96771_ok,t96772_ok,t96773_ok,t96774_ok]
  decide +kernel
def t59175 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59175_ok : checkTreeNode 11 72 9 [3,1,0,2,8,5,0,7,0,6] [] [] t59175 = true := by
  decide +kernel
def t59174 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59174_ok : checkTreeNode 11 72 9 [3,1,8,2,0,5,0,7,0,6] [] [] t59174 = true := by
  decide +kernel
def t59173 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59173_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,7,0,6] [8] [] t59173 = true := by
  decide +kernel
def t59172 : CertTree := (.branch false t96767 [(2,t96768),(4,t96769),(7,t96770)])
theorem t59172_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,7,0,8,6] [] [] t59172 = true := by
  dsimp only [t59172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96767_ok,t96768_ok,t96769_ok,t96770_ok]
  decide +kernel
def t59171 : CertTree := (.branch false t96763 [(2,t96764),(4,t96765),(8,t96766)])
theorem t59171_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,7,8,0,6] [] [] t59171 = true := by
  dsimp only [t59171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96763_ok,t96764_ok,t96765_ok,t96766_ok]
  decide +kernel
def t59170 : CertTree := (.dual 5000 [(185,p 0x555290714830941442083c718838c2),(278,p 0x555290712830841442082c518820c2)] [])
theorem t59170_ok : checkTreeNode 11 72 9 [3,1,0,2,8,5,7,0,0,6] [] [] t59170 = true := by
  decide +kernel
def t59169 : CertTree := (.conflictDup 0 3 5 7)
theorem t59169_ok : checkTreeNode 11 72 9 [3,1,8,2,0,5,7,0,0,6] [] [] t59169 = true := by
  decide +kernel
def t59168 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59168_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,7,0,0,6] [8] [] t59168 = true := by
  decide +kernel
def t59167 : CertTree := (.branch false t96759 [(2,t96760),(4,t96761),(6,t96762)])
theorem t59167_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,8,6,7] [] [] t59167 = true := by
  dsimp only [t59167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96759_ok,t96760_ok,t96761_ok,t96762_ok]
  decide +kernel
def t59166 : CertTree := (.conflictDup 5 7 8 10)
theorem t59166_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,8,0,6,7] [] [] t59166 = true := by
  decide +kernel
def t59165 : CertTree := (.conflictDup 4 6 8 10)
theorem t59165_ok : checkTreeNode 11 72 9 [3,1,0,2,8,5,0,0,6,7] [] [] t59165 = true := by
  decide +kernel
def t59164 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t59164_ok : checkTreeNode 11 72 9 [3,1,8,2,0,5,0,0,6,7] [] [] t59164 = true := by
  decide +kernel
def t59163 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59163_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,0,6,7] [8] [] t59163 = true := by
  decide +kernel
def t59162 : CertTree := (.branch false t96755 [(2,t96756),(4,t96757),(6,t96758)])
theorem t59162_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,7,6,8] [] [] t59162 = true := by
  dsimp only [t59162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96755_ok,t96756_ok,t96757_ok,t96758_ok]
  decide +kernel
def t59161 : CertTree := (.conflictDup 5 7 7 9)
theorem t59161_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,8,7,6,0] [] [] t59161 = true := by
  decide +kernel
def t59160 : CertTree := (.conflictDup 4 6 7 9)
theorem t59160_ok : checkTreeNode 11 72 9 [3,1,0,2,8,5,0,7,6,0] [] [] t59160 = true := by
  decide +kernel
def t59159 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t59159_ok : checkTreeNode 11 72 9 [3,1,8,2,0,5,0,7,6,0] [] [] t59159 = true := by
  decide +kernel
def t59158 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t59158_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,7,6,0] [8] [] t59158 = true := by
  decide +kernel
def t59157 : CertTree := (.branch false t96751 [(2,t96752),(4,t96753),(6,t96754)])
theorem t59157_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,6,8,7] [] [] t59157 = true := by
  dsimp only [t59157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96751_ok,t96752_ok,t96753_ok,t96754_ok]
  decide +kernel
def t59156 : CertTree := (.dual 4999 [(128,p 0x54a4a0524e25262239482c518828c2),(513,p 0x54a4a0524e25261e394824418820c2),(128,p 0x2a4a5025271e314824418820c2)] [])
theorem t59156_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,8,6,0,7] [] [] t59156 = true := by
  decide +kernel
def t59155 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59155_ok : checkTreeNode 11 72 9 [3,1,0,2,8,5,0,6,0,7] [] [] t59155 = true := by
  decide +kernel
def t59154 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59154_ok : checkTreeNode 11 72 9 [3,1,8,2,0,5,0,6,0,7] [] [] t59154 = true := by
  decide +kernel
def t59153 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59153_ok : checkTreeNode 11 72 9 [3,1,0,2,0,5,0,6,0,7] [8] [] t59153 = true := by
  decide +kernel
def t30125 : CertTree := (.branch false t59198 [(2,t59199),(4,t59200),(5,t59201),(7,t59202)])
theorem t30125_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,5,0,7,6] [] [] t30125 = true := by
  dsimp only [t30125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59198_ok,t59199_ok,t59200_ok,t59201_ok,t59202_ok]
  decide +kernel
def t30124 : CertTree := (.branch false t59193 [(2,t59194),(4,t59195),(5,t59196),(8,t59197)])
theorem t30124_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,5,7,0,6] [] [] t30124 = true := by
  dsimp only [t30124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59193_ok,t59194_ok,t59195_ok,t59196_ok,t59197_ok]
  decide +kernel
def t30123 : CertTree := (.branch false t59188 [(2,t59189),(4,t59190),(7,t59191),(8,t59192)])
theorem t30123_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,5,0,0,6] [] [] t30123 = true := by
  dsimp only [t30123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59188_ok,t59189_ok,t59190_ok,t59191_ok,t59192_ok]
  decide +kernel
def t30122 : CertTree := (.dual 10000 [(741,p 0xaaa520e4c831441882c518828c2),(370,p 0xaaa520e44731439882c518828c2)] [])
theorem t30122_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,5,0,0,6] [] [] t30122 = true := by
  decide +kernel
def t30121 : CertTree := (.dual 30 [(1,p 0xaaa520e5511ca40c51852882942),(2,p 0x2aa9483913c62902946),(2,p 0x54a42079a2948),(1,p 0x29291a294a)] [])
theorem t30121_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,5,0,0,6] [] [] t30121 = true := by
  decide +kernel
def t30120 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30120_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,5,0,0,6] [7] [] t30120 = true := by
  decide +kernel
def t30119 : CertTree := (.branch false t59183 [(2,t59184),(4,t59185),(5,t59186),(7,t59187)])
theorem t30119_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,5,0,6,7] [] [] t30119 = true := by
  dsimp only [t30119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59183_ok,t59184_ok,t59185_ok,t59186_ok,t59187_ok]
  decide +kernel
def t30118 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t30118_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,5,7,6,0] [] [] t30118 = true := by
  decide +kernel
def t30117 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e39482c518820c2),(666,p 0x1529492a520e21061e39482c418820c2),(4667,p 0x5294)] [])
theorem t30117_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,5,0,6,0] [] [] t30117 = true := by
  decide +kernel
def t30116 : CertTree := (.dual 9 [(1,p 0x1529492a520e44731439882c518828c2),(2,p 0x14a508420318c)] [])
theorem t30116_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,5,0,6,0] [] [] t30116 = true := by
  decide +kernel
def t30115 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30115_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,5,0,6,0] [] [] t30115 = true := by
  decide +kernel
def t30114 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30114_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,5,0,6,0] [7] [] t30114 = true := by
  decide +kernel
def t30113 : CertTree := (.branch false t59178 [(2,t59179),(4,t59180),(6,t59181),(7,t59182)])
theorem t30113_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,0,7,6] [] [] t30113 = true := by
  dsimp only [t30113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59178_ok,t59179_ok,t59180_ok,t59181_ok,t59182_ok]
  decide +kernel
def t30112 : CertTree := (.branch false t59173 [(2,t59174),(4,t59175),(6,t59176),(8,t59177)])
theorem t30112_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,7,0,6] [] [] t30112 = true := by
  dsimp only [t30112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59173_ok,t59174_ok,t59175_ok,t59176_ok,t59177_ok]
  decide +kernel
def t30111 : CertTree := (.branch false t59168 [(2,t59169),(4,t59170),(7,t59171),(8,t59172)])
theorem t30111_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,7,0,0,6] [] [] t30111 = true := by
  dsimp only [t30111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59168_ok,t59169_ok,t59170_ok,t59171_ok,t59172_ok]
  decide +kernel
def t30110 : CertTree := (.dual 9997 [(833,p 0xaaaa92730839441c834618830c2),(1667,p 0x264210)] [])
theorem t30110_ok : checkTreeNode 11 72 8 [3,1,0,2,7,5,0,0,0,6] [] [] t30110 = true := by
  decide +kernel
def t30109 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t30109_ok : checkTreeNode 11 72 8 [3,1,7,2,0,5,0,0,0,6] [] [] t30109 = true := by
  decide +kernel
def t30108 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30108_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,0,0,6] [7] [] t30108 = true := by
  decide +kernel
def t30107 : CertTree := (.branch false t59163 [(2,t59164),(4,t59165),(6,t59166),(7,t59167)])
theorem t30107_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,0,6,7] [] [] t30107 = true := by
  dsimp only [t30107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59163_ok,t59164_ok,t59165_ok,t59166_ok,t59167_ok]
  decide +kernel
def t30106 : CertTree := (.branch false t59158 [(2,t59159),(4,t59160),(6,t59161),(9,t59162)])
theorem t30106_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,7,6,0] [] [] t30106 = true := by
  dsimp only [t30106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59158_ok,t59159_ok,t59160_ok,t59161_ok,t59162_ok]
  decide +kernel
def t30105 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e39482c518820c2),(666,p 0x1529492a520e21061e39482c418820c2),(4667,p 0x5294)] [])
theorem t30105_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,7,0,6,0] [] [] t30105 = true := by
  decide +kernel
def t30104 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30104_ok : checkTreeNode 11 72 8 [3,1,0,2,7,5,0,0,6,0] [] [] t30104 = true := by
  decide +kernel
def t30103 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30103_ok : checkTreeNode 11 72 8 [3,1,7,2,0,5,0,0,6,0] [] [] t30103 = true := by
  decide +kernel
def t30102 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30102_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,0,6,0] [7] [] t30102 = true := by
  decide +kernel
def t30101 : CertTree := (.branch false t59153 [(2,t59154),(4,t59155),(6,t59156),(8,t59157)])
theorem t30101_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,6,0,7] [] [] t30101 = true := by
  dsimp only [t30101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59153_ok,t59154_ok,t59155_ok,t59156_ok,t59157_ok]
  decide +kernel
def t30100 : CertTree := (.dual 17 [(1,p 0x15294914a41528e622414834618828c2),(1,p 0x15294914a41320e61a314824418820c2)] [])
theorem t30100_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,6,7,0] [] [] t30100 = true := by
  decide +kernel
def t30099 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t30099_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,7,6,0,0] [] [] t30099 = true := by
  decide +kernel
def t30098 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t30098_ok : checkTreeNode 11 72 8 [3,1,0,2,7,5,0,6,0,0] [] [] t30098 = true := by
  decide +kernel
def t30097 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30097_ok : checkTreeNode 11 72 8 [3,1,7,2,0,5,0,6,0,0] [] [] t30097 = true := by
  decide +kernel
def t30096 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30096_ok : checkTreeNode 11 72 8 [3,1,0,2,0,5,0,6,0,0] [7] [] t30096 = true := by
  decide +kernel
def t12395 : CertTree := (.branch false t30120 [(2,t30121),(4,t30122),(5,t30123),(7,t30124),(8,t30125)])
theorem t12395_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,5,0,0,6] [] [] t12395 = true := by
  dsimp only [t12395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30120_ok,t30121_ok,t30122_ok,t30123_ok,t30124_ok,t30125_ok]
  decide +kernel
def t12394 : CertTree := (.branch false t30114 [(2,t30115),(4,t30116),(5,t30117),(7,t30118),(9,t30119)])
theorem t12394_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,5,0,6,0] [] [] t12394 = true := by
  dsimp only [t12394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30114_ok,t30115_ok,t30116_ok,t30117_ok,t30118_ok,t30119_ok]
  decide +kernel
def t12393 : CertTree := (.dual 9999 [(435,p 0x2aa94940a49c9a239482c518828c2),(435,p 0x2aa94940a49c99e39482c418820c2),(434,p 0x2aa94940a49c89e31482c418820c2),(1305,p 0x2a4a52)] [])
theorem t12393_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,5,6,0,0] [] [] t12393 = true := by
  decide +kernel
def t12392 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12392_ok : checkTreeNode 11 72 7 [3,1,0,2,0,6,5,0,0,0] [] [] t12392 = true := by
  decide +kernel
def t12391 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12391_ok : checkTreeNode 11 72 7 [3,1,0,2,6,0,5,0,0,0] [] [] t12391 = true := by
  decide +kernel
def t12390 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12390_ok : checkTreeNode 11 72 7 [3,1,6,2,0,0,5,0,0,0] [] [] t12390 = true := by
  decide +kernel
def t12389 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t12389_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,5,0,0,0] [6] [] t12389 = true := by
  decide +kernel
def t12388 : CertTree := (.branch false t30108 [(2,t30109),(4,t30110),(6,t30111),(7,t30112),(8,t30113)])
theorem t12388_ok : checkTreeNode 11 72 7 [3,1,0,2,0,5,0,0,0,6] [] [] t12388 = true := by
  dsimp only [t12388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30108_ok,t30109_ok,t30110_ok,t30111_ok,t30112_ok,t30113_ok]
  decide +kernel
def t12387 : CertTree := (.branch false t30102 [(2,t30103),(4,t30104),(6,t30105),(7,t30106),(9,t30107)])
theorem t12387_ok : checkTreeNode 11 72 7 [3,1,0,2,0,5,0,0,6,0] [] [] t12387 = true := by
  dsimp only [t12387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30102_ok,t30103_ok,t30104_ok,t30105_ok,t30106_ok,t30107_ok]
  decide +kernel
def t12386 : CertTree := (.branch false t30096 [(2,t30097),(4,t30098),(6,t30099),(8,t30100),(9,t30101)])
theorem t12386_ok : checkTreeNode 11 72 7 [3,1,0,2,0,5,0,6,0,0] [] [] t12386 = true := by
  dsimp only [t12386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30096_ok,t30097_ok,t30098_ok,t30099_ok,t30100_ok,t30101_ok]
  decide +kernel
def t12385 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12385_ok : checkTreeNode 11 72 7 [3,1,0,2,0,5,6,0,0,0] [] [] t12385 = true := by
  decide +kernel
def t12384 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12384_ok : checkTreeNode 11 72 7 [3,1,0,2,6,5,0,0,0,0] [] [] t12384 = true := by
  decide +kernel
def t12383 : CertTree := (.dual 30 [(1,p 0x2aaaaa9473111ca40c51852882942),(2,p 0xaaaaaa41cc3c62902946),(2,p 0x55554f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12383_ok : checkTreeNode 11 72 7 [3,1,6,2,0,5,0,0,0,0] [] [] t12383 = true := by
  decide +kernel
def t12382 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t12382_ok : checkTreeNode 11 72 7 [3,1,0,2,0,5,0,0,0,0] [6] [] t12382 = true := by
  decide +kernel
def t3862 : CertTree := (.branch false t12389 [(2,t12390),(4,t12391),(5,t12392),(7,t12393),(8,t12394),(9,t12395)])
theorem t3862_ok : checkTreeNode 11 72 6 [3,1,0,2,0,0,5,0,0,0] [] [] t3862 = true := by
  dsimp only [t3862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12389_ok,t12390_ok,t12391_ok,t12392_ok,t12393_ok,t12394_ok,t12395_ok]
  decide +kernel
def t3861 : CertTree := (.branch false t12382 [(2,t12383),(4,t12384),(6,t12385),(7,t12386),(8,t12387),(9,t12388)])
theorem t3861_ok : checkTreeNode 11 72 6 [3,1,0,2,0,5,0,0,0,0] [] [] t3861 = true := by
  dsimp only [t3861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12382_ok,t12383_ok,t12384_ok,t12385_ok,t12386_ok,t12387_ok,t12388_ok]
  decide +kernel
end Pure11L72
