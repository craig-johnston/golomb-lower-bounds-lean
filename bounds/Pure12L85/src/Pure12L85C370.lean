import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210732 : CertTree := (.conflictDup 0 3 7 9)
theorem t210732_ok : checkTreeNode 12 85 17 [1,14,4,9,12,11,6,16,3,5,2] [] [] t210732 = true := by
  decide +kernel
def t210731 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210731_ok : checkTreeNode 12 85 17 [1,14,4,9,12,11,6,0,3,5,2] [16] [] t210731 = true := by
  decide +kernel
def t209725 : CertTree := (.branch false t210731 [(7,t210732)])
theorem t209725_ok : checkTreeNode 12 85 16 [1,14,4,9,12,11,6,0,3,5,2] [] [] t209725 = true := by
  dsimp only [t209725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210731_ok,t210732_ok]
  decide +kernel
def t206247 : CertTree := (.conflictDup 5 7 7 9)
theorem t206247_ok : checkTreeNode 12 85 15 [1,0,4,9,12,11,6,14,3,5,2] [] [] t206247 = true := by
  decide +kernel
def t206246 : CertTree := (.advance 0 2 t209725)
theorem t206246_ok : checkTreeNode 12 85 15 [1,14,4,9,12,11,6,0,3,5,2] [] [] t206246 = true := by
  dsimp only [t206246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209725_ok]
  decide +kernel
def t206245 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206245_ok : checkTreeNode 12 85 15 [1,0,4,9,12,11,6,0,3,5,2] [14] [] t206245 = true := by
  decide +kernel
def t196828 : CertTree := (.conflictDup 3 5 7 11)
theorem t196828_ok : checkTreeNode 12 85 14 [1,0,4,12,11,9,6,13,3,5,2] [] [] t196828 = true := by
  decide +kernel
def t196827 : CertTree := (.dual 2 [(1,p 0x4a10)] [])
theorem t196827_ok : checkTreeNode 12 85 14 [1,13,4,12,11,9,6,0,3,5,2] [] [] t196827 = true := by
  decide +kernel
def t196826 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196826_ok : checkTreeNode 12 85 14 [1,0,4,12,11,9,6,0,3,5,2] [13] [] t196826 = true := by
  decide +kernel
def t196825 : CertTree := (.conflictDup 3 5 7 10)
theorem t196825_ok : checkTreeNode 12 85 14 [1,0,4,12,9,11,6,13,3,5,2] [] [] t196825 = true := by
  decide +kernel
def t196824 : CertTree := (.conflictDup 1 3 5 7)
theorem t196824_ok : checkTreeNode 12 85 14 [1,13,4,12,9,11,6,0,3,5,2] [] [] t196824 = true := by
  decide +kernel
def t196823 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196823_ok : checkTreeNode 12 85 14 [1,0,4,12,9,11,6,0,3,5,2] [13] [] t196823 = true := by
  decide +kernel
def t196822 : CertTree := (.conflictDup 4 6 7 10)
theorem t196822_ok : checkTreeNode 12 85 14 [1,0,4,11,9,12,6,13,3,5,2] [] [] t196822 = true := by
  decide +kernel
def t196821 : CertTree := (.conflictDup 0 3 5 7)
theorem t196821_ok : checkTreeNode 12 85 14 [1,13,4,11,9,12,6,0,3,5,2] [] [] t196821 = true := by
  decide +kernel
def t196820 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196820_ok : checkTreeNode 12 85 14 [1,0,4,11,9,12,6,0,3,5,2] [13] [] t196820 = true := by
  decide +kernel
def t196819 : CertTree := (.branch false t206245 [(1,t206246),(7,t206247)])
theorem t196819_ok : checkTreeNode 12 85 14 [1,0,4,9,12,11,6,0,3,5,2] [] [] t196819 = true := by
  dsimp only [t196819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206245_ok,t206246_ok,t206247_ok]
  decide +kernel
def t196818 : CertTree := (.conflictDup 3 5 7 11)
theorem t196818_ok : checkTreeNode 12 85 14 [1,0,4,12,11,6,9,13,3,5,2] [] [] t196818 = true := by
  decide +kernel
def t196817 : CertTree := (.conflictDup 1 3 4 6)
theorem t196817_ok : checkTreeNode 12 85 14 [1,13,4,12,11,6,9,0,3,5,2] [] [] t196817 = true := by
  decide +kernel
def t196816 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196816_ok : checkTreeNode 12 85 14 [1,0,4,12,11,6,9,0,3,5,2] [13] [] t196816 = true := by
  decide +kernel
def t196815 : CertTree := (.conflictDup 3 5 7 10)
theorem t196815_ok : checkTreeNode 12 85 14 [1,0,4,12,9,6,11,13,3,5,2] [] [] t196815 = true := by
  decide +kernel
def t196814 : CertTree := (.conflictDup 1 3 5 7)
theorem t196814_ok : checkTreeNode 12 85 14 [1,13,4,12,9,6,11,0,3,5,2] [] [] t196814 = true := by
  decide +kernel
def t196813 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196813_ok : checkTreeNode 12 85 14 [1,0,4,12,9,6,11,0,3,5,2] [13] [] t196813 = true := by
  decide +kernel
def t196812 : CertTree := (.conflictDup 4 7 7 10)
theorem t196812_ok : checkTreeNode 12 85 14 [1,0,4,0,10,7,5,13,3,6,2] [] [] t196812 = true := by
  decide +kernel
def t196811 : CertTree := (.conflictDup 2 4 4 6)
theorem t196811_ok : checkTreeNode 12 85 14 [1,0,4,13,10,7,5,0,3,6,2] [] [] t196811 = true := by
  decide +kernel
def t196810 : CertTree := (.conflictDup 1 3 4 6)
theorem t196810_ok : checkTreeNode 12 85 14 [1,13,4,0,10,7,5,0,3,6,2] [] [] t196810 = true := by
  decide +kernel
def t196809 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t196809_ok : checkTreeNode 12 85 14 [1,0,4,0,10,7,5,0,3,6,2] [13] [] t196809 = true := by
  decide +kernel
def t196808 : CertTree := (.conflictDup 4 7 7 10)
theorem t196808_ok : checkTreeNode 12 85 14 [1,0,4,12,7,10,5,13,3,6,2] [] [] t196808 = true := by
  decide +kernel
def t196807 : CertTree := (.conflictDup 1 3 4 6)
theorem t196807_ok : checkTreeNode 12 85 14 [1,13,4,12,7,10,5,0,3,6,2] [] [] t196807 = true := by
  decide +kernel
def t196806 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196806_ok : checkTreeNode 12 85 14 [1,0,4,12,7,10,5,0,3,6,2] [13] [] t196806 = true := by
  decide +kernel
def t176814 : CertTree := (.conflictDup 4 6 7 10)
theorem t176814_ok : checkTreeNode 12 85 13 [1,0,4,0,11,9,6,12,3,5,2] [] [] t176814 = true := by
  decide +kernel
def t176813 : CertTree := (.branch false t196826 [(1,t196827),(7,t196828)])
theorem t176813_ok : checkTreeNode 12 85 13 [1,0,4,12,11,9,6,0,3,5,2] [] [] t176813 = true := by
  dsimp only [t176813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196826_ok,t196827_ok,t196828_ok]
  decide +kernel
def t176812 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t176812_ok : checkTreeNode 12 85 13 [1,12,4,0,11,9,6,0,3,5,2] [] [] t176812 = true := by
  decide +kernel
def t176811 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176811_ok : checkTreeNode 12 85 13 [1,0,4,0,11,9,6,0,3,5,2] [12] [] t176811 = true := by
  decide +kernel
def t176810 : CertTree := (.conflictDup 4 6 7 10)
theorem t176810_ok : checkTreeNode 12 85 13 [1,0,4,0,9,11,6,12,3,5,2] [] [] t176810 = true := by
  decide +kernel
def t176809 : CertTree := (.branch false t196823 [(1,t196824),(7,t196825)])
theorem t176809_ok : checkTreeNode 12 85 13 [1,0,4,12,9,11,6,0,3,5,2] [] [] t176809 = true := by
  dsimp only [t176809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196823_ok,t196824_ok,t196825_ok]
  decide +kernel
def t176808 : CertTree := (.conflictDup 0 3 5 7)
theorem t176808_ok : checkTreeNode 12 85 13 [1,12,4,0,9,11,6,0,3,5,2] [] [] t176808 = true := by
  decide +kernel
def t176807 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176807_ok : checkTreeNode 12 85 13 [1,0,4,0,9,11,6,0,3,5,2] [12] [] t176807 = true := by
  decide +kernel
def t176806 : CertTree := (.conflictDup 3 5 7 10)
theorem t176806_ok : checkTreeNode 12 85 13 [1,0,4,11,9,0,6,12,3,5,2] [] [] t176806 = true := by
  decide +kernel
def t176805 : CertTree := (.branch false t196820 [(1,t196821),(7,t196822)])
theorem t176805_ok : checkTreeNode 12 85 13 [1,0,4,11,9,12,6,0,3,5,2] [] [] t176805 = true := by
  dsimp only [t176805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196820_ok,t196821_ok,t196822_ok]
  decide +kernel
def t176804 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t176804_ok : checkTreeNode 12 85 13 [1,12,4,11,9,0,6,0,3,5,2] [] [] t176804 = true := by
  decide +kernel
def t176803 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176803_ok : checkTreeNode 12 85 13 [1,0,4,11,9,0,6,0,3,5,2] [12] [] t176803 = true := by
  decide +kernel
def t176802 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t176802_ok : checkTreeNode 12 85 13 [1,0,4,9,0,11,6,12,3,5,2] [] [] t176802 = true := by
  decide +kernel
def t176801 : CertTree := (.advance 2 4 t196819)
theorem t176801_ok : checkTreeNode 12 85 13 [1,0,4,9,12,11,6,0,3,5,2] [] [] t176801 = true := by
  dsimp only [t176801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196819_ok]
  decide +kernel
def t176800 : CertTree := (.conflictDup 0 3 5 7)
theorem t176800_ok : checkTreeNode 12 85 13 [1,12,4,9,0,11,6,0,3,5,2] [] [] t176800 = true := by
  decide +kernel
def t176799 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t176799_ok : checkTreeNode 12 85 13 [1,0,4,9,0,11,6,0,3,5,2] [12] [] t176799 = true := by
  decide +kernel
def t176798 : CertTree := (.conflictDup 5 7 7 9)
theorem t176798_ok : checkTreeNode 12 85 13 [1,0,4,0,11,6,9,12,3,5,2] [] [] t176798 = true := by
  decide +kernel
def t176797 : CertTree := (.branch false t196816 [(1,t196817),(7,t196818)])
theorem t176797_ok : checkTreeNode 12 85 13 [1,0,4,12,11,6,9,0,3,5,2] [] [] t176797 = true := by
  dsimp only [t176797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196816_ok,t196817_ok,t196818_ok]
  decide +kernel
def t176796 : CertTree := (.conflictDup 0 3 4 6)
theorem t176796_ok : checkTreeNode 12 85 13 [1,12,4,0,11,6,9,0,3,5,2] [] [] t176796 = true := by
  decide +kernel
def t176795 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176795_ok : checkTreeNode 12 85 13 [1,0,4,0,11,6,9,0,3,5,2] [12] [] t176795 = true := by
  decide +kernel
def t176794 : CertTree := (.conflictDup 4 6 7 9)
theorem t176794_ok : checkTreeNode 12 85 13 [1,0,4,0,9,6,11,12,3,5,2] [] [] t176794 = true := by
  decide +kernel
def t176793 : CertTree := (.branch false t196813 [(1,t196814),(7,t196815)])
theorem t176793_ok : checkTreeNode 12 85 13 [1,0,4,12,9,6,11,0,3,5,2] [] [] t176793 = true := by
  dsimp only [t176793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196813_ok,t196814_ok,t196815_ok]
  decide +kernel
def t176792 : CertTree := (.conflictDup 0 3 5 7)
theorem t176792_ok : checkTreeNode 12 85 13 [1,12,4,0,9,6,11,0,3,5,2] [] [] t176792 = true := by
  decide +kernel
def t176791 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176791_ok : checkTreeNode 12 85 13 [1,0,4,0,9,6,11,0,3,5,2] [12] [] t176791 = true := by
  decide +kernel
def t176790 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t176790_ok : checkTreeNode 12 85 13 [1,0,4,9,0,6,11,12,3,5,2] [] [] t176790 = true := by
  decide +kernel
def t176789 : CertTree := (.dual 16 [(2,p 0x2e4a0e2106122082),(1,p 0x25080e1882)] [])
theorem t176789_ok : checkTreeNode 12 85 13 [1,0,4,9,12,6,11,0,3,5,2] [] [] t176789 = true := by
  decide +kernel
def t176788 : CertTree := (.conflictDup 0 3 5 7)
theorem t176788_ok : checkTreeNode 12 85 13 [1,12,4,9,0,6,11,0,3,5,2] [] [] t176788 = true := by
  decide +kernel
def t176787 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t176787_ok : checkTreeNode 12 85 13 [1,0,4,9,0,6,11,0,3,5,2] [12] [] t176787 = true := by
  decide +kernel
def t176786 : CertTree := (.branch false t196809 [(1,t196810),(3,t196811),(7,t196812)])
theorem t176786_ok : checkTreeNode 12 85 13 [1,0,4,0,10,7,5,0,3,6,2] [] [] t176786 = true := by
  dsimp only [t176786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196809_ok,t196810_ok,t196811_ok,t196812_ok]
  decide +kernel
def t176785 : CertTree := (.conflictDup 5 7 7 9)
theorem t176785_ok : checkTreeNode 12 85 13 [1,0,4,0,7,10,5,12,3,6,2] [] [] t176785 = true := by
  decide +kernel
def t176784 : CertTree := (.branch false t196806 [(1,t196807),(7,t196808)])
theorem t176784_ok : checkTreeNode 12 85 13 [1,0,4,12,7,10,5,0,3,6,2] [] [] t176784 = true := by
  dsimp only [t176784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196806_ok,t196807_ok,t196808_ok]
  decide +kernel
def t176783 : CertTree := (.conflictDup 0 3 4 6)
theorem t176783_ok : checkTreeNode 12 85 13 [1,12,4,0,7,10,5,0,3,6,2] [] [] t176783 = true := by
  decide +kernel
def t176782 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176782_ok : checkTreeNode 12 85 13 [1,0,4,0,7,10,5,0,3,6,2] [12] [] t176782 = true := by
  decide +kernel
def t176781 : CertTree := (.conflictDup 2 5 7 10)
theorem t176781_ok : checkTreeNode 12 85 13 [1,0,4,10,7,0,5,12,3,6,2] [] [] t176781 = true := by
  decide +kernel
def t176780 : CertTree := (.conflictDup 3 5 5 7)
theorem t176780_ok : checkTreeNode 12 85 13 [1,0,4,10,7,12,5,0,3,6,2] [] [] t176780 = true := by
  decide +kernel
def t176779 : CertTree := (.conflictDup 0 3 3 5)
theorem t176779_ok : checkTreeNode 12 85 13 [1,12,4,10,7,0,5,0,3,6,2] [] [] t176779 = true := by
  decide +kernel
def t176778 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176778_ok : checkTreeNode 12 85 13 [1,0,4,10,7,0,5,0,3,6,2] [12] [] t176778 = true := by
  decide +kernel
def t176777 : CertTree := (.conflictDup 4 6 8 11)
theorem t176777_ok : checkTreeNode 12 85 13 [1,6,4,0,9,8,5,0,3,12,2] [] [] t176777 = true := by
  decide +kernel
def t176776 : CertTree := (.conflictDup 4 6 6 8)
theorem t176776_ok : checkTreeNode 12 85 13 [1,6,4,0,9,8,5,12,3,0,2] [] [] t176776 = true := by
  decide +kernel
def t176775 : CertTree := (.conflictDup 1 4 4 7)
theorem t176775_ok : checkTreeNode 12 85 13 [1,6,4,12,9,8,5,0,3,0,2] [] [] t176775 = true := by
  decide +kernel
def t176774 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176774_ok : checkTreeNode 12 85 13 [1,6,4,0,9,8,5,0,3,0,2] [12] [] t176774 = true := by
  decide +kernel
def t176773 : CertTree := (.conflictDup 5 7 9 11)
theorem t176773_ok : checkTreeNode 12 85 13 [1,6,4,0,8,9,5,0,3,12,2] [] [] t176773 = true := by
  decide +kernel
def t176772 : CertTree := (.conflictDup 4 6 6 8)
theorem t176772_ok : checkTreeNode 12 85 13 [1,6,4,0,8,9,5,12,3,0,2] [] [] t176772 = true := by
  decide +kernel
def t176771 : CertTree := (.conflictDup 1 4 4 7)
theorem t176771_ok : checkTreeNode 12 85 13 [1,6,4,12,8,9,5,0,3,0,2] [] [] t176771 = true := by
  decide +kernel
def t176770 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176770_ok : checkTreeNode 12 85 13 [1,6,4,0,8,9,5,0,3,0,2] [12] [] t176770 = true := by
  decide +kernel
def t143564 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t143564_ok : checkTreeNode 12 85 12 [1,0,4,0,0,9,6,11,3,5,2] [] [] t143564 = true := by
  decide +kernel
def t143563 : CertTree := (.branch false t176811 [(1,t176812),(3,t176813),(7,t176814)])
theorem t143563_ok : checkTreeNode 12 85 12 [1,0,4,0,11,9,6,0,3,5,2] [] [] t143563 = true := by
  dsimp only [t143563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176811_ok,t176812_ok,t176813_ok,t176814_ok]
  decide +kernel
def t143562 : CertTree := (.conflictDup 2 4 5 7)
theorem t143562_ok : checkTreeNode 12 85 12 [1,0,4,11,0,9,6,0,3,5,2] [] [] t143562 = true := by
  decide +kernel
def t143561 : CertTree := (.conflictDup 1 3 5 7)
theorem t143561_ok : checkTreeNode 12 85 12 [1,11,4,0,0,9,6,0,3,5,2] [] [] t143561 = true := by
  decide +kernel
def t143560 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t143560_ok : checkTreeNode 12 85 12 [1,0,4,0,0,9,6,0,3,5,2] [11] [] t143560 = true := by
  decide +kernel
def t143559 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t143559_ok : checkTreeNode 12 85 12 [1,0,4,0,9,0,6,11,3,5,2] [] [] t143559 = true := by
  decide +kernel
def t143558 : CertTree := (.branch false t176807 [(1,t176808),(3,t176809),(7,t176810)])
theorem t143558_ok : checkTreeNode 12 85 12 [1,0,4,0,9,11,6,0,3,5,2] [] [] t143558 = true := by
  dsimp only [t143558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176807_ok,t176808_ok,t176809_ok,t176810_ok]
  decide +kernel
def t143557 : CertTree := (.branch false t176803 [(1,t176804),(5,t176805),(7,t176806)])
theorem t143557_ok : checkTreeNode 12 85 12 [1,0,4,11,9,0,6,0,3,5,2] [] [] t143557 = true := by
  dsimp only [t143557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176803_ok,t176804_ok,t176805_ok,t176806_ok]
  decide +kernel
def t143556 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t143556_ok : checkTreeNode 12 85 12 [1,11,4,0,9,0,6,0,3,5,2] [] [] t143556 = true := by
  decide +kernel
def t143555 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t143555_ok : checkTreeNode 12 85 12 [1,0,4,0,9,0,6,0,3,5,2] [11] [] t143555 = true := by
  decide +kernel
def t143554 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t143554_ok : checkTreeNode 12 85 12 [1,0,4,9,0,0,6,11,3,5,2] [] [] t143554 = true := by
  decide +kernel
def t143553 : CertTree := (.branch false t176799 [(1,t176800),(4,t176801),(7,t176802)])
theorem t143553_ok : checkTreeNode 12 85 12 [1,0,4,9,0,11,6,0,3,5,2] [] [] t143553 = true := by
  dsimp only [t143553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176799_ok,t176800_ok,t176801_ok,t176802_ok]
  decide +kernel
def t143552 : CertTree := (.dual 6 [(1,p 0xb92838f1cc5122082)] [])
theorem t143552_ok : checkTreeNode 12 85 12 [1,0,4,9,11,0,6,0,3,5,2] [] [] t143552 = true := by
  decide +kernel
def t143551 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t143551_ok : checkTreeNode 12 85 12 [1,11,4,9,0,0,6,0,3,5,2] [] [] t143551 = true := by
  decide +kernel
def t143550 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t143550_ok : checkTreeNode 12 85 12 [1,0,4,9,0,0,6,0,3,5,2] [11] [] t143550 = true := by
  decide +kernel
def t143549 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t143549_ok : checkTreeNode 12 85 12 [1,0,4,0,0,6,9,11,3,5,2] [] [] t143549 = true := by
  decide +kernel
def t143548 : CertTree := (.branch false t176795 [(1,t176796),(3,t176797),(7,t176798)])
theorem t143548_ok : checkTreeNode 12 85 12 [1,0,4,0,11,6,9,0,3,5,2] [] [] t143548 = true := by
  dsimp only [t143548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176795_ok,t176796_ok,t176797_ok,t176798_ok]
  decide +kernel
def t143547 : CertTree := (.conflictDup 2 4 5 7)
theorem t143547_ok : checkTreeNode 12 85 12 [1,0,4,11,0,6,9,0,3,5,2] [] [] t143547 = true := by
  decide +kernel
def t143546 : CertTree := (.conflictDup 1 3 5 7)
theorem t143546_ok : checkTreeNode 12 85 12 [1,11,4,0,0,6,9,0,3,5,2] [] [] t143546 = true := by
  decide +kernel
def t143545 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t143545_ok : checkTreeNode 12 85 12 [1,0,4,0,0,6,9,0,3,5,2] [11] [] t143545 = true := by
  decide +kernel
def t143544 : CertTree := (.dual 10000 [(833,p 0x1320e60e728d14830e1882),(1667,p 0x88e730b10830e1882)] [])
theorem t143544_ok : checkTreeNode 12 85 12 [1,0,4,0,9,6,0,11,3,5,2] [] [] t143544 = true := by
  decide +kernel
def t143543 : CertTree := (.branch false t176791 [(1,t176792),(3,t176793),(7,t176794)])
theorem t143543_ok : checkTreeNode 12 85 12 [1,0,4,0,9,6,11,0,3,5,2] [] [] t143543 = true := by
  dsimp only [t143543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176791_ok,t176792_ok,t176793_ok,t176794_ok]
  decide +kernel
def t143542 : CertTree := (.conflictDup 2 4 4 6)
theorem t143542_ok : checkTreeNode 12 85 12 [1,0,4,11,9,6,0,0,3,5,2] [] [] t143542 = true := by
  decide +kernel
def t143541 : CertTree := (.conflictDup 1 3 4 6)
theorem t143541_ok : checkTreeNode 12 85 12 [1,11,4,0,9,6,0,0,3,5,2] [] [] t143541 = true := by
  decide +kernel
def t143540 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t143540_ok : checkTreeNode 12 85 12 [1,0,4,0,9,6,0,0,3,5,2] [11] [] t143540 = true := by
  decide +kernel
def t143539 : CertTree := (.dual 10000 [(234,p 0x172ce61e394818a3122082),(351,p 0x151ce61e314814a3122082),(351,p 0x131ce61e314814a30e1882),(204,p 0x98e730f18a40e1882),(410,p 0x78e730d14a40e1882),(175,p 0x78e730d14a40a1082),(1140,p 0x39ce14a50a1082)] [])
theorem t143539_ok : checkTreeNode 12 85 12 [1,0,4,9,0,6,0,11,3,5,2] [] [] t143539 = true := by
  decide +kernel
def t143538 : CertTree := (.branch false t176787 [(1,t176788),(4,t176789),(7,t176790)])
theorem t143538_ok : checkTreeNode 12 85 12 [1,0,4,9,0,6,11,0,3,5,2] [] [] t143538 = true := by
  dsimp only [t143538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176787_ok,t176788_ok,t176789_ok,t176790_ok]
  decide +kernel
def t143537 : CertTree := (.dual 16 [(2,p 0xba641cc1ce5122082),(1,p 0x4cf1ce60e1882)] [])
theorem t143537_ok : checkTreeNode 12 85 12 [1,0,4,9,11,6,0,0,3,5,2] [] [] t143537 = true := by
  decide +kernel
def t143536 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t143536_ok : checkTreeNode 12 85 12 [1,11,4,9,0,6,0,0,3,5,2] [] [] t143536 = true := by
  decide +kernel
def t143535 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t143535_ok : checkTreeNode 12 85 12 [1,0,4,9,0,6,0,0,3,5,2] [11] [] t143535 = true := by
  decide +kernel
def t143534 : CertTree := (.advance 5 7 t176786)
theorem t143534_ok : checkTreeNode 12 85 12 [1,0,4,0,10,7,5,0,3,6,2] [] [] t143534 = true := by
  dsimp only [t143534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176786_ok]
  decide +kernel
def t143533 : CertTree := (.branch false t176782 [(1,t176783),(3,t176784),(7,t176785)])
theorem t143533_ok : checkTreeNode 12 85 12 [1,0,4,0,7,10,5,0,3,6,2] [] [] t143533 = true := by
  dsimp only [t143533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176782_ok,t176783_ok,t176784_ok,t176785_ok]
  decide +kernel
def t143532 : CertTree := (.branch false t176778 [(1,t176779),(5,t176780),(7,t176781)])
theorem t143532_ok : checkTreeNode 12 85 12 [1,0,4,10,7,0,5,0,3,6,2] [] [] t143532 = true := by
  dsimp only [t143532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176778_ok,t176779_ok,t176780_ok,t176781_ok]
  decide +kernel
def t143531 : CertTree := (.branch false t176774 [(3,t176775),(7,t176776),(9,t176777)])
theorem t143531_ok : checkTreeNode 12 85 12 [1,6,4,0,9,8,5,0,3,0,2] [] [] t143531 = true := by
  dsimp only [t143531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176774_ok,t176775_ok,t176776_ok,t176777_ok]
  decide +kernel
def t143530 : CertTree := (.branch false t176770 [(3,t176771),(7,t176772),(9,t176773)])
theorem t143530_ok : checkTreeNode 12 85 12 [1,6,4,0,8,9,5,0,3,0,2] [] [] t143530 = true := by
  dsimp only [t143530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176770_ok,t176771_ok,t176772_ok,t176773_ok]
  decide +kernel
def t104383 : CertTree := (.branch false t143560 [(1,t143561),(3,t143562),(4,t143563),(7,t143564)])
theorem t104383_ok : checkTreeNode 12 85 11 [1,0,4,0,0,9,6,0,3,5,2] [] [] t104383 = true := by
  dsimp only [t104383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143560_ok,t143561_ok,t143562_ok,t143563_ok,t143564_ok]
  decide +kernel
def t104382 : CertTree := (.branch false t143555 [(1,t143556),(3,t143557),(5,t143558),(7,t143559)])
theorem t104382_ok : checkTreeNode 12 85 11 [1,0,4,0,9,0,6,0,3,5,2] [] [] t104382 = true := by
  dsimp only [t104382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143555_ok,t143556_ok,t143557_ok,t143558_ok,t143559_ok]
  decide +kernel
def t104381 : CertTree := (.branch false t143550 [(1,t143551),(4,t143552),(5,t143553),(7,t143554)])
theorem t104381_ok : checkTreeNode 12 85 11 [1,0,4,9,0,0,6,0,3,5,2] [] [] t104381 = true := by
  dsimp only [t104381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143550_ok,t143551_ok,t143552_ok,t143553_ok,t143554_ok]
  decide +kernel
def t104380 : CertTree := (.branch false t143545 [(1,t143546),(3,t143547),(4,t143548),(7,t143549)])
theorem t104380_ok : checkTreeNode 12 85 11 [1,0,4,0,0,6,9,0,3,5,2] [] [] t104380 = true := by
  dsimp only [t104380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143545_ok,t143546_ok,t143547_ok,t143548_ok,t143549_ok]
  decide +kernel
def t104379 : CertTree := (.branch false t143540 [(1,t143541),(3,t143542),(6,t143543),(7,t143544)])
theorem t104379_ok : checkTreeNode 12 85 11 [1,0,4,0,9,6,0,0,3,5,2] [] [] t104379 = true := by
  dsimp only [t104379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143540_ok,t143541_ok,t143542_ok,t143543_ok,t143544_ok]
  decide +kernel
def t104378 : CertTree := (.branch false t143535 [(1,t143536),(4,t143537),(6,t143538),(7,t143539)])
theorem t104378_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,0,0,3,5,2] [] [] t104378 = true := by
  dsimp only [t104378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143535_ok,t143536_ok,t143537_ok,t143538_ok,t143539_ok]
  decide +kernel
def t104377 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t104377_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,5,10,3,6,2] [] [] t104377 = true := by
  decide +kernel
def t104376 : CertTree := (.advance 8 11 t143534)
theorem t104376_ok : checkTreeNode 12 85 11 [1,0,4,0,10,7,5,0,3,6,2] [] [] t104376 = true := by
  dsimp only [t104376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143534_ok]
  decide +kernel
def t104375 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e394818a3122082),(2,p 0x14a50a1082)] [])
theorem t104375_ok : checkTreeNode 12 85 11 [1,0,4,10,0,7,5,0,3,6,2] [] [] t104375 = true := by
  decide +kernel
def t104374 : CertTree := (.conflictDup 0 2 8 11)
theorem t104374_ok : checkTreeNode 12 85 11 [1,10,4,0,0,7,5,0,3,6,2] [] [] t104374 = true := by
  decide +kernel
def t104373 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t104373_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,5,0,3,6,2] [10] [] t104373 = true := by
  decide +kernel
def t104372 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104372_ok : checkTreeNode 12 85 11 [1,0,4,0,7,0,5,10,3,6,2] [] [] t104372 = true := by
  decide +kernel
def t104371 : CertTree := (.advance 8 11 t143533)
theorem t104371_ok : checkTreeNode 12 85 11 [1,0,4,0,7,10,5,0,3,6,2] [] [] t104371 = true := by
  dsimp only [t104371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143533_ok]
  decide +kernel
def t104370 : CertTree := (.advance 8 11 t143532)
theorem t104370_ok : checkTreeNode 12 85 11 [1,0,4,10,7,0,5,0,3,6,2] [] [] t104370 = true := by
  dsimp only [t104370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143532_ok]
  decide +kernel
def t104369 : CertTree := (.conflictDup 0 2 8 11)
theorem t104369_ok : checkTreeNode 12 85 11 [1,10,4,0,7,0,5,0,3,6,2] [] [] t104369 = true := by
  decide +kernel
def t104368 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t104368_ok : checkTreeNode 12 85 11 [1,0,4,0,7,0,5,0,3,6,2] [10] [] t104368 = true := by
  decide +kernel
def t104367 : CertTree := (.conflictDup 0 3 9 11)
theorem t104367_ok : checkTreeNode 12 85 11 [1,7,4,0,6,9,5,0,3,10,2] [] [] t104367 = true := by
  decide +kernel
def t104366 : CertTree := (.conflictDup 4 6 6 8)
theorem t104366_ok : checkTreeNode 12 85 11 [1,7,4,0,6,9,5,10,3,0,2] [] [] t104366 = true := by
  decide +kernel
def t104365 : CertTree := (.conflictDup 2 4 5 7)
theorem t104365_ok : checkTreeNode 12 85 11 [1,7,4,10,6,9,5,0,3,0,2] [] [] t104365 = true := by
  decide +kernel
def t104364 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104364_ok : checkTreeNode 12 85 11 [1,7,4,0,6,9,5,0,3,0,2] [10] [] t104364 = true := by
  decide +kernel
def t104363 : CertTree := (.advance 0 3 t143531)
theorem t104363_ok : checkTreeNode 12 85 11 [1,6,4,0,9,8,5,0,3,0,2] [] [] t104363 = true := by
  dsimp only [t104363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143531_ok]
  decide +kernel
def t104362 : CertTree := (.advance 0 3 t143530)
theorem t104362_ok : checkTreeNode 12 85 11 [1,6,4,0,8,9,5,0,3,0,2] [] [] t104362 = true := by
  dsimp only [t104362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143530_ok]
  decide +kernel
def t66498 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t66498_ok : checkTreeNode 12 85 10 [1,0,4,0,0,0,6,9,3,5,2] [] [] t66498 = true := by
  decide +kernel
def t66497 : CertTree := (.advance 8 11 t104383)
theorem t66497_ok : checkTreeNode 12 85 10 [1,0,4,0,0,9,6,0,3,5,2] [] [] t66497 = true := by
  dsimp only [t66497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104383_ok]
  decide +kernel
def t66496 : CertTree := (.advance 8 11 t104382)
theorem t66496_ok : checkTreeNode 12 85 10 [1,0,4,0,9,0,6,0,3,5,2] [] [] t66496 = true := by
  dsimp only [t66496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104382_ok]
  decide +kernel
def t66495 : CertTree := (.advance 8 11 t104381)
theorem t66495_ok : checkTreeNode 12 85 10 [1,0,4,9,0,0,6,0,3,5,2] [] [] t66495 = true := by
  dsimp only [t66495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104381_ok]
  decide +kernel
def t66494 : CertTree := (.conflictDup 0 2 8 11)
theorem t66494_ok : checkTreeNode 12 85 10 [1,9,4,0,0,0,6,0,3,5,2] [] [] t66494 = true := by
  decide +kernel
def t66493 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t66493_ok : checkTreeNode 12 85 10 [1,0,4,0,0,0,6,0,3,5,2] [9] [] t66493 = true := by
  decide +kernel
def t66492 : CertTree := (.dual 10000 [(234,p 0x2e59cc3cf1883122082),(351,p 0x2a39cc3cd1483122082),(351,p 0x2639cc3cd14830e1882),(204,p 0x2639cc3cd10830e1882),(410,p 0x1e39cc34b10830e1882),(146,p 0x1e39cc34b10830a1082),(29,p 0x78e730d14840a1082),(1140,p 0xe738b10840a1082)] [])
theorem t66492_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,0,9,3,5,2] [] [] t66492 = true := by
  decide +kernel
def t66491 : CertTree := (.advance 8 11 t104380)
theorem t66491_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,9,0,3,5,2] [] [] t66491 = true := by
  dsimp only [t66491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104380_ok]
  decide +kernel
def t66490 : CertTree := (.advance 8 11 t104379)
theorem t66490_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,0,0,3,5,2] [] [] t66490 = true := by
  dsimp only [t66490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104379_ok]
  decide +kernel
def t66489 : CertTree := (.advance 8 11 t104378)
theorem t66489_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,0,0,3,5,2] [] [] t66489 = true := by
  dsimp only [t66489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104378_ok]
  decide +kernel
def t66488 : CertTree := (.conflictDup 0 2 8 11)
theorem t66488_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,0,0,3,5,2] [] [] t66488 = true := by
  decide +kernel
def t66487 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t66487_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,0,0,3,5,2] [9] [] t66487 = true := by
  decide +kernel
def t66486 : CertTree := (.branch false t104373 [(1,t104374),(3,t104375),(4,t104376),(7,t104377)])
theorem t66486_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,5,0,3,6,2] [] [] t66486 = true := by
  dsimp only [t66486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104373_ok,t104374_ok,t104375_ok,t104376_ok,t104377_ok]
  decide +kernel
def t66485 : CertTree := (.branch false t104368 [(1,t104369),(3,t104370),(5,t104371),(7,t104372)])
theorem t66485_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,5,0,3,6,2] [] [] t66485 = true := by
  dsimp only [t66485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104368_ok,t104369_ok,t104370_ok,t104371_ok,t104372_ok]
  decide +kernel
def t66484 : CertTree := (.conflictDup 1 3 9 11)
theorem t66484_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,5,0,3,9,2] [] [] t66484 = true := by
  decide +kernel
def t66483 : CertTree := (.conflictDup 0 3 7 9)
theorem t66483_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,5,9,3,0,2] [] [] t66483 = true := by
  decide +kernel
def t66482 : CertTree := (.branch false t104364 [(3,t104365),(7,t104366),(9,t104367)])
theorem t66482_ok : checkTreeNode 12 85 10 [1,7,4,0,6,9,5,0,3,0,2] [] [] t66482 = true := by
  dsimp only [t66482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104364_ok,t104365_ok,t104366_ok,t104367_ok]
  decide +kernel
def t66481 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66481_ok : checkTreeNode 12 85 10 [1,7,4,9,6,0,5,0,3,0,2] [] [] t66481 = true := by
  decide +kernel
def t66480 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66480_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,5,0,3,0,2] [9] [] t66480 = true := by
  decide +kernel
def t66479 : CertTree := (.conflictDup 0 3 9 11)
theorem t66479_ok : checkTreeNode 12 85 10 [1,6,4,0,0,8,5,0,3,9,2] [] [] t66479 = true := by
  decide +kernel
def t66478 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t66478_ok : checkTreeNode 12 85 10 [1,6,4,0,0,8,5,9,3,0,2] [] [] t66478 = true := by
  decide +kernel
def t66477 : CertTree := (.advance 1 3 t104363)
theorem t66477_ok : checkTreeNode 12 85 10 [1,6,4,0,9,8,5,0,3,0,2] [] [] t66477 = true := by
  dsimp only [t66477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104363_ok]
  decide +kernel
def t66476 : CertTree := (.conflictDup 2 4 5 7)
theorem t66476_ok : checkTreeNode 12 85 10 [1,6,4,9,0,8,5,0,3,0,2] [] [] t66476 = true := by
  decide +kernel
def t66475 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66475_ok : checkTreeNode 12 85 10 [1,6,4,0,0,8,5,0,3,0,2] [9] [] t66475 = true := by
  decide +kernel
def t66474 : CertTree := (.conflictDup 0 3 9 11)
theorem t66474_ok : checkTreeNode 12 85 10 [1,6,4,0,8,0,5,0,3,9,2] [] [] t66474 = true := by
  decide +kernel
def t66473 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c731458a41842082102)] [])
theorem t66473_ok : checkTreeNode 12 85 10 [1,6,4,0,8,0,5,9,3,0,2] [] [] t66473 = true := by
  decide +kernel
def t66472 : CertTree := (.advance 1 3 t104362)
theorem t66472_ok : checkTreeNode 12 85 10 [1,6,4,0,8,9,5,0,3,0,2] [] [] t66472 = true := by
  dsimp only [t66472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104362_ok]
  decide +kernel
def t66471 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t66471_ok : checkTreeNode 12 85 10 [1,6,4,9,8,0,5,0,3,0,2] [] [] t66471 = true := by
  decide +kernel
def t66470 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66470_ok : checkTreeNode 12 85 10 [1,6,4,0,8,0,5,0,3,0,2] [9] [] t66470 = true := by
  decide +kernel
def t35744 : CertTree := (.branch false t66493 [(1,t66494),(3,t66495),(4,t66496),(5,t66497),(7,t66498)])
theorem t35744_ok : checkTreeNode 12 85 9 [1,0,4,0,0,0,6,0,3,5,2] [] [] t35744 = true := by
  dsimp only [t35744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66493_ok,t66494_ok,t66495_ok,t66496_ok,t66497_ok,t66498_ok]
  decide +kernel
def t35743 : CertTree := (.branch false t66487 [(1,t66488),(3,t66489),(4,t66490),(6,t66491),(7,t66492)])
theorem t35743_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,0,3,5,2] [] [] t35743 = true := by
  dsimp only [t35743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66487_ok,t66488_ok,t66489_ok,t66490_ok,t66491_ok,t66492_ok]
  decide +kernel
def t35742 : CertTree := (.advance 8 10 t66486)
theorem t35742_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,5,0,3,6,2] [] [] t35742 = true := by
  dsimp only [t35742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66486_ok]
  decide +kernel
def t35741 : CertTree := (.advance 8 10 t66485)
theorem t35741_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,5,0,3,6,2] [] [] t35741 = true := by
  dsimp only [t35741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66485_ok]
  decide +kernel
def t35740 : CertTree := (.conflictDup 5 7 7 9)
theorem t35740_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,5,8,3,7,2] [] [] t35740 = true := by
  decide +kernel
def t35739 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x12840b10830e1882)] [])
theorem t35739_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,5,0,3,7,2] [] [] t35739 = true := by
  decide +kernel
def t35738 : CertTree := (.conflictDup 2 4 8 11)
theorem t35738_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,5,0,3,7,2] [] [] t35738 = true := by
  decide +kernel
def t35737 : CertTree := (.conflictDup 0 2 9 11)
theorem t35737_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,5,0,3,7,2] [] [] t35737 = true := by
  decide +kernel
def t35736 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t35736_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,5,0,3,7,2] [8] [] t35736 = true := by
  decide +kernel
def t35735 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t35735_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,5,8,3,7,2] [] [] t35735 = true := by
  decide +kernel
def t35734 : CertTree := (.dual 10003 [(417,p 0x2e5a0e2d0612828f1c83162882),(833,p 0x990838b10830e1882),(833,p 0x12840b10830e1882)] [])
theorem t35734_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,5,0,3,7,2] [] [] t35734 = true := by
  decide +kernel
def t35733 : CertTree := (.conflictDup 2 4 8 11)
theorem t35733_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,5,0,3,7,2] [] [] t35733 = true := by
  decide +kernel
def t35732 : CertTree := (.conflictDup 0 2 9 11)
theorem t35732_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,5,0,3,7,2] [] [] t35732 = true := by
  decide +kernel
def t35731 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t35731_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,5,0,3,7,2] [8] [] t35731 = true := by
  decide +kernel
def t35730 : CertTree := (.branch false t66480 [(3,t66481),(5,t66482),(7,t66483),(9,t66484)])
theorem t35730_ok : checkTreeNode 12 85 9 [1,7,4,0,6,0,5,0,3,0,2] [] [] t35730 = true := by
  dsimp only [t35730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66480_ok,t66481_ok,t66482_ok,t66483_ok,t66484_ok]
  decide +kernel
def t35729 : CertTree := (.conflictDup 1 3 9 11)
theorem t35729_ok : checkTreeNode 12 85 9 [1,6,4,0,0,0,5,0,3,8,2] [] [] t35729 = true := by
  decide +kernel
def t35728 : CertTree := (.conflictDup 0 3 7 9)
theorem t35728_ok : checkTreeNode 12 85 9 [1,6,4,0,0,0,5,8,3,0,2] [] [] t35728 = true := by
  decide +kernel
def t35727 : CertTree := (.branch false t66475 [(3,t66476),(4,t66477),(7,t66478),(9,t66479)])
theorem t35727_ok : checkTreeNode 12 85 9 [1,6,4,0,0,8,5,0,3,0,2] [] [] t35727 = true := by
  dsimp only [t35727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66475_ok,t66476_ok,t66477_ok,t66478_ok,t66479_ok]
  decide +kernel
def t35726 : CertTree := (.branch false t66470 [(3,t66471),(5,t66472),(7,t66473),(9,t66474)])
theorem t35726_ok : checkTreeNode 12 85 9 [1,6,4,0,8,0,5,0,3,0,2] [] [] t35726 = true := by
  dsimp only [t35726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66470_ok,t66471_ok,t66472_ok,t66473_ok,t66474_ok]
  decide +kernel
def t35725 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35725_ok : checkTreeNode 12 85 9 [1,6,4,8,0,0,5,0,3,0,2] [] [] t35725 = true := by
  decide +kernel
def t35724 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t35724_ok : checkTreeNode 12 85 9 [1,6,4,0,0,0,5,0,3,0,2] [8] [] t35724 = true := by
  decide +kernel
def t18074 : CertTree := (.advance 8 10 t35744)
theorem t18074_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,6,0,3,5,2] [] [] t18074 = true := by
  dsimp only [t18074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35744_ok]
  decide +kernel
def t18073 : CertTree := (.advance 8 10 t35743)
theorem t18073_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,0,3,5,2] [] [] t18073 = true := by
  dsimp only [t18073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35743_ok]
  decide +kernel
def t18072 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t18072_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,5,7,3,6,2] [] [] t18072 = true := by
  decide +kernel
def t18071 : CertTree := (.advance 9 11 t35742)
theorem t18071_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,5,0,3,6,2] [] [] t18071 = true := by
  dsimp only [t18071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35742_ok]
  decide +kernel
def t18070 : CertTree := (.advance 9 11 t35741)
theorem t18070_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,5,0,3,6,2] [] [] t18070 = true := by
  dsimp only [t18070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35741_ok]
  decide +kernel
def t18069 : CertTree := (.conflictDup 2 4 8 11)
theorem t18069_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,5,0,3,6,2] [] [] t18069 = true := by
  decide +kernel
def t18068 : CertTree := (.conflictDup 0 2 9 11)
theorem t18068_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,5,0,3,6,2] [] [] t18068 = true := by
  decide +kernel
def t18067 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t18067_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,5,0,3,6,2] [7] [] t18067 = true := by
  decide +kernel
def t18066 : CertTree := (.branch false t35736 [(1,t35737),(3,t35738),(4,t35739),(7,t35740)])
theorem t18066_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,5,0,3,7,2] [] [] t18066 = true := by
  dsimp only [t18066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35736_ok,t35737_ok,t35738_ok,t35739_ok,t35740_ok]
  decide +kernel
def t18065 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t18065_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,5,7,3,0,2] [] [] t18065 = true := by
  decide +kernel
def t18064 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18064_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,5,0,3,0,2] [] [] t18064 = true := by
  decide +kernel
def t18063 : CertTree := (.conflictDup 2 4 5 7)
theorem t18063_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,5,0,3,0,2] [] [] t18063 = true := by
  decide +kernel
def t18062 : CertTree := (.conflictDup 1 3 5 7)
theorem t18062_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,5,0,3,0,2] [] [] t18062 = true := by
  decide +kernel
def t18061 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t18061_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,5,0,3,0,2] [7] [] t18061 = true := by
  decide +kernel
def t18060 : CertTree := (.branch false t35731 [(1,t35732),(3,t35733),(5,t35734),(7,t35735)])
theorem t18060_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,5,0,3,7,2] [] [] t18060 = true := by
  dsimp only [t18060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35731_ok,t35732_ok,t35733_ok,t35734_ok,t35735_ok]
  decide +kernel
def t18059 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t18059_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,5,7,3,0,2] [] [] t18059 = true := by
  decide +kernel
def t18058 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18058_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,5,0,3,0,2] [] [] t18058 = true := by
  decide +kernel
def t18057 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18057_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,5,0,3,0,2] [] [] t18057 = true := by
  decide +kernel
def t18056 : CertTree := (.advance 0 2 t35730)
theorem t18056_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,5,0,3,0,2] [] [] t18056 = true := by
  dsimp only [t18056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35730_ok]
  decide +kernel
def t18055 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t18055_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,5,0,3,0,2] [7] [] t18055 = true := by
  decide +kernel
def t18054 : CertTree := (.conflictDup 2 4 8 10)
theorem t18054_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,5,0,3,7,2] [] [] t18054 = true := by
  decide +kernel
def t18053 : CertTree := (.conflictDup 2 4 7 9)
theorem t18053_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,5,7,3,0,2] [] [] t18053 = true := by
  decide +kernel
def t18052 : CertTree := (.dual 10001 [(448,p 0x172d492e5a0e25061e39481ca3162882),(448,p 0x172d492e520e25061e394818a3122082),(223,p 0xb96a49325071a294814a3122082),(597,p 0x5cb524421014a50e1882)] [])
theorem t18052_ok : checkTreeNode 12 85 8 [1,0,4,6,0,7,5,0,3,0,2] [] [] t18052 = true := by
  decide +kernel
def t18051 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18051_ok : checkTreeNode 12 85 8 [1,0,4,6,7,0,5,0,3,0,2] [] [] t18051 = true := by
  decide +kernel
def t18050 : CertTree := (.dual 10002 [(556,p 0x172d492e4a0e4cf18a40c51852882942),(1111,p 0x2e5a924c941c79a2948),(555,p 0x2e5a9244841c79a2948)] [])
theorem t18050_ok : checkTreeNode 12 85 8 [1,7,4,6,0,0,5,0,3,0,2] [] [] t18050 = true := by
  decide +kernel
def t18049 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t18049_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,5,0,3,0,2] [7] [] t18049 = true := by
  decide +kernel
def t18048 : CertTree := (.branch false t35724 [(3,t35725),(4,t35726),(5,t35727),(7,t35728),(9,t35729)])
theorem t18048_ok : checkTreeNode 12 85 8 [1,6,4,0,0,0,5,0,3,0,2] [] [] t18048 = true := by
  dsimp only [t18048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35724_ok,t35725_ok,t35726_ok,t35727_ok,t35728_ok,t35729_ok]
  decide +kernel
def t8452 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t8452_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,6,3,5,2] [] [] t8452 = true := by
  decide +kernel
def t8451 : CertTree := (.advance 9 11 t18074)
theorem t8451_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,6,0,3,5,2] [] [] t8451 = true := by
  dsimp only [t8451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18074_ok]
  decide +kernel
def t8450 : CertTree := (.advance 9 11 t18073)
theorem t8450_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,0,3,5,2] [] [] t8450 = true := by
  dsimp only [t8450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18073_ok]
  decide +kernel
def t8449 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t8449_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,0,3,5,2] [] [] t8449 = true := by
  decide +kernel
def t8448 : CertTree := (.conflictDup 2 4 8 11)
theorem t8448_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,0,3,5,2] [] [] t8448 = true := by
  decide +kernel
def t8447 : CertTree := (.conflictDup 0 2 9 11)
theorem t8447_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,0,3,5,2] [] [] t8447 = true := by
  decide +kernel
def t8446 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t8446_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,0,3,5,2] [6] [] t8446 = true := by
  decide +kernel
def t8445 : CertTree := (.branch false t18067 [(1,t18068),(3,t18069),(4,t18070),(5,t18071),(7,t18072)])
theorem t8445_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,0,3,6,2] [] [] t8445 = true := by
  dsimp only [t8445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18067_ok,t18068_ok,t18069_ok,t18070_ok,t18071_ok,t18072_ok]
  decide +kernel
def t8444 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39344f1883162882),(181,p 0x2e5a922d4816a39344b1483162882),(115,p 0x2e5a922d4816a39344b1483122082),(181,p 0x2e5a922d4816a39144b1483122082),(148,p 0x16a5112c910830e1882),(148,p 0x5a9444b10840e1882),(543,p 0x5a9434b10840a1082),(148,p 0x16a50d14a50a1082)] [])
theorem t8444_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,6,3,0,2] [] [] t8444 = true := by
  decide +kernel
def t8443 : CertTree := (.branch false t18061 [(1,t18062),(3,t18063),(4,t18064),(7,t18065),(9,t18066)])
theorem t8443_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,5,0,3,0,2] [] [] t8443 = true := by
  dsimp only [t8443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18061_ok,t18062_ok,t18063_ok,t18064_ok,t18065_ok,t18066_ok]
  decide +kernel
def t8442 : CertTree := (.branch false t18055 [(1,t18056),(3,t18057),(5,t18058),(7,t18059),(9,t18060)])
theorem t8442_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,5,0,3,0,2] [] [] t8442 = true := by
  dsimp only [t8442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18055_ok,t18056_ok,t18057_ok,t18058_ok,t18059_ok,t18060_ok]
  decide +kernel
def t8441 : CertTree := (.branch false t18049 [(1,t18050),(4,t18051),(5,t18052),(7,t18053),(9,t18054)])
theorem t8441_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,5,0,3,0,2] [] [] t8441 = true := by
  dsimp only [t8441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18049_ok,t18050_ok,t18051_ok,t18052_ok,t18053_ok,t18054_ok]
  decide +kernel
def t8440 : CertTree := (.advance 0 2 t18048)
theorem t8440_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,5,0,3,0,2] [] [] t8440 = true := by
  dsimp only [t8440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18048_ok]
  decide +kernel
def t8439 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t8439_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,5,0,3,0,2] [6] [] t8439 = true := by
  decide +kernel
def t3190 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t3190_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,0,3,0,2] [5] [] t3190 = true := by
  decide +kernel
def t3189 : CertTree := (.branch false t8446 [(1,t8447),(3,t8448),(4,t8449),(5,t8450),(6,t8451),(7,t8452)])
theorem t3189_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,0,3,5,2] [] [] t3189 = true := by
  dsimp only [t3189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8446_ok,t8447_ok,t8448_ok,t8449_ok,t8450_ok,t8451_ok,t8452_ok]
  decide +kernel
def t3188 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3188_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,5,3,0,2] [] [] t3188 = true := by
  decide +kernel
def t3187 : CertTree := (.branch false t8439 [(1,t8440),(3,t8441),(4,t8442),(5,t8443),(7,t8444),(9,t8445)])
theorem t3187_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,5,0,3,0,2] [] [] t3187 = true := by
  dsimp only [t3187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8439_ok,t8440_ok,t8441_ok,t8442_ok,t8443_ok,t8444_ok,t8445_ok]
  decide +kernel
end Pure12L85
