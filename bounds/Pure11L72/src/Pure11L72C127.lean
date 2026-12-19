import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226332 : CertTree := (.conflictDup 3 6 7 10)
theorem t226332_ok : checkTreeNode 11 72 16 [1,7,11,13,9,3,2,15,4,6] [] [] t226332 = true := by
  decide +kernel
def t226331 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226331_ok : checkTreeNode 11 72 16 [1,7,11,13,9,3,2,0,4,6] [15] [] t226331 = true := by
  decide +kernel
def t221464 : CertTree := (.branch false t226331 [(7,t226332)])
theorem t221464_ok : checkTreeNode 11 72 15 [1,7,11,13,9,3,2,0,4,6] [] [] t221464 = true := by
  dsimp only [t221464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226331_ok,t226332_ok]
  decide +kernel
def t210223 : CertTree := (.conflictDup 0 3 6 9)
theorem t210223_ok : checkTreeNode 11 72 14 [1,7,11,0,9,3,2,13,4,6] [] [] t210223 = true := by
  decide +kernel
def t210222 : CertTree := (.advance 4 7 t221464)
theorem t210222_ok : checkTreeNode 11 72 14 [1,7,11,13,9,3,2,0,4,6] [] [] t210222 = true := by
  dsimp only [t210222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221464_ok]
  decide +kernel
def t210221 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t210221_ok : checkTreeNode 11 72 14 [1,7,11,0,9,3,2,0,4,6] [13] [] t210221 = true := by
  decide +kernel
def t210220 : CertTree := (.conflictDup 4 7 7 9)
theorem t210220_ok : checkTreeNode 11 72 14 [1,7,11,9,12,3,2,13,4,6] [] [] t210220 = true := by
  decide +kernel
def t210219 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t210219_ok : checkTreeNode 11 72 14 [1,7,11,9,12,3,2,0,4,6] [13] [] t210219 = true := by
  decide +kernel
def t188295 : CertTree := (.conflictDup 4 7 7 9)
theorem t188295_ok : checkTreeNode 11 72 13 [1,8,0,7,11,3,2,12,4,6] [] [] t188295 = true := by
  decide +kernel
def t188294 : CertTree := (.conflictDup 0 3 3 6)
theorem t188294_ok : checkTreeNode 11 72 13 [1,8,12,7,11,3,2,0,4,6] [] [] t188294 = true := by
  decide +kernel
def t188293 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188293_ok : checkTreeNode 11 72 13 [1,8,0,7,11,3,2,0,4,6] [12] [] t188293 = true := by
  decide +kernel
def t188292 : CertTree := (.conflictDup 2 4 6 9)
theorem t188292_ok : checkTreeNode 11 72 13 [1,8,11,7,0,3,2,12,4,6] [] [] t188292 = true := by
  decide +kernel
def t188291 : CertTree := (.conflictDup 1 3 3 5)
theorem t188291_ok : checkTreeNode 11 72 13 [1,8,11,7,12,3,2,0,4,6] [] [] t188291 = true := by
  decide +kernel
def t188290 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188290_ok : checkTreeNode 11 72 13 [1,8,11,7,0,3,2,0,4,6] [12] [] t188290 = true := by
  decide +kernel
def t188289 : CertTree := (.conflictDup 0 3 7 9)
theorem t188289_ok : checkTreeNode 11 72 13 [1,8,7,11,0,3,2,12,4,6] [] [] t188289 = true := by
  decide +kernel
def t188288 : CertTree := (.conflictDup 1 3 4 6)
theorem t188288_ok : checkTreeNode 11 72 13 [1,8,7,11,12,3,2,0,4,6] [] [] t188288 = true := by
  decide +kernel
def t188287 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188287_ok : checkTreeNode 11 72 13 [1,8,7,11,0,3,2,0,4,6] [12] [] t188287 = true := by
  decide +kernel
def t188286 : CertTree := (.branch false t210221 [(3,t210222),(7,t210223)])
theorem t188286_ok : checkTreeNode 11 72 13 [1,7,11,0,9,3,2,0,4,6] [] [] t188286 = true := by
  dsimp only [t188286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210221_ok,t210222_ok,t210223_ok]
  decide +kernel
def t188285 : CertTree := (.conflictDup 4 7 7 9)
theorem t188285_ok : checkTreeNode 11 72 13 [1,7,0,9,11,3,2,12,4,6] [] [] t188285 = true := by
  decide +kernel
def t188284 : CertTree := (.conflictDup 0 3 3 5)
theorem t188284_ok : checkTreeNode 11 72 13 [1,7,12,9,11,3,2,0,4,6] [] [] t188284 = true := by
  decide +kernel
def t188283 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188283_ok : checkTreeNode 11 72 13 [1,7,0,9,11,3,2,0,4,6] [12] [] t188283 = true := by
  decide +kernel
def t188282 : CertTree := (.conflictDup 1 3 6 9)
theorem t188282_ok : checkTreeNode 11 72 13 [1,7,11,9,0,3,2,12,4,6] [] [] t188282 = true := by
  decide +kernel
def t188281 : CertTree := (.branch false t210219 [(7,t210220)])
theorem t188281_ok : checkTreeNode 11 72 13 [1,7,11,9,12,3,2,0,4,6] [] [] t188281 = true := by
  dsimp only [t188281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210219_ok,t210220_ok]
  decide +kernel
def t188280 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188280_ok : checkTreeNode 11 72 13 [1,7,11,9,0,3,2,0,4,6] [12] [] t188280 = true := by
  decide +kernel
def t188279 : CertTree := (.conflictDup 1 3 7 9)
theorem t188279_ok : checkTreeNode 11 72 13 [1,7,9,11,0,3,2,12,4,6] [] [] t188279 = true := by
  decide +kernel
def t188278 : CertTree := (.conflictDup 0 3 4 7)
theorem t188278_ok : checkTreeNode 11 72 13 [1,7,9,11,12,3,2,0,4,6] [] [] t188278 = true := by
  decide +kernel
def t188277 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t188277_ok : checkTreeNode 11 72 13 [1,7,9,11,0,3,2,0,4,6] [12] [] t188277 = true := by
  decide +kernel
def t188276 : CertTree := (.conflictDup 2 4 7 9)
theorem t188276_ok : checkTreeNode 11 72 13 [1,8,6,10,0,3,2,12,4,7] [] [] t188276 = true := by
  decide +kernel
def t188275 : CertTree := (.conflictDup 0 3 4 6)
theorem t188275_ok : checkTreeNode 11 72 13 [1,8,6,10,12,3,2,0,4,7] [] [] t188275 = true := by
  decide +kernel
def t188274 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t188274_ok : checkTreeNode 11 72 13 [1,8,6,10,0,3,2,0,4,7] [12] [] t188274 = true := by
  decide +kernel
def t157763 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t157763_ok : checkTreeNode 11 72 12 [1,8,0,7,0,3,2,11,4,6] [] [] t157763 = true := by
  decide +kernel
def t157762 : CertTree := (.branch false t188293 [(2,t188294),(7,t188295)])
theorem t157762_ok : checkTreeNode 11 72 12 [1,8,0,7,11,3,2,0,4,6] [] [] t157762 = true := by
  dsimp only [t157762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188293_ok,t188294_ok,t188295_ok]
  decide +kernel
def t157761 : CertTree := (.branch false t188290 [(4,t188291),(7,t188292)])
theorem t157761_ok : checkTreeNode 11 72 12 [1,8,11,7,0,3,2,0,4,6] [] [] t157761 = true := by
  dsimp only [t157761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188290_ok,t188291_ok,t188292_ok]
  decide +kernel
def t157760 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t157760_ok : checkTreeNode 11 72 12 [1,8,0,7,0,3,2,0,4,6] [11] [] t157760 = true := by
  decide +kernel
def t157759 : CertTree := (.conflictDup 1 3 7 9)
theorem t157759_ok : checkTreeNode 11 72 12 [1,8,7,0,0,3,2,11,4,6] [] [] t157759 = true := by
  decide +kernel
def t157758 : CertTree := (.conflictDup 0 3 4 7)
theorem t157758_ok : checkTreeNode 11 72 12 [1,8,7,0,11,3,2,0,4,6] [] [] t157758 = true := by
  decide +kernel
def t157757 : CertTree := (.branch false t188287 [(4,t188288),(7,t188289)])
theorem t157757_ok : checkTreeNode 11 72 12 [1,8,7,11,0,3,2,0,4,6] [] [] t157757 = true := by
  dsimp only [t157757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188287_ok,t188288_ok,t188289_ok]
  decide +kernel
def t157756 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t157756_ok : checkTreeNode 11 72 12 [1,8,7,0,0,3,2,0,4,6] [11] [] t157756 = true := by
  decide +kernel
def t157755 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t157755_ok : checkTreeNode 11 72 12 [1,7,0,0,9,3,2,11,4,6] [] [] t157755 = true := by
  decide +kernel
def t157754 : CertTree := (.dual 11 [(1,p 0xa94838a4184a0a2c418820c2),(4,p 0x18c6)] [])
theorem t157754_ok : checkTreeNode 11 72 12 [1,7,0,11,9,3,2,0,4,6] [] [] t157754 = true := by
  decide +kernel
def t157753 : CertTree := (.advance 4 6 t188286)
theorem t157753_ok : checkTreeNode 11 72 12 [1,7,11,0,9,3,2,0,4,6] [] [] t157753 = true := by
  dsimp only [t157753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188286_ok]
  decide +kernel
def t157752 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t157752_ok : checkTreeNode 11 72 12 [1,7,0,0,9,3,2,0,4,6] [11] [] t157752 = true := by
  decide +kernel
def t157751 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t157751_ok : checkTreeNode 11 72 12 [1,7,0,9,0,3,2,11,4,6] [] [] t157751 = true := by
  decide +kernel
def t157750 : CertTree := (.branch false t188283 [(2,t188284),(7,t188285)])
theorem t157750_ok : checkTreeNode 11 72 12 [1,7,0,9,11,3,2,0,4,6] [] [] t157750 = true := by
  dsimp only [t157750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188283_ok,t188284_ok,t188285_ok]
  decide +kernel
def t157749 : CertTree := (.branch false t188280 [(4,t188281),(7,t188282)])
theorem t157749_ok : checkTreeNode 11 72 12 [1,7,11,9,0,3,2,0,4,6] [] [] t157749 = true := by
  dsimp only [t157749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188280_ok,t188281_ok,t188282_ok]
  decide +kernel
def t157748 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t157748_ok : checkTreeNode 11 72 12 [1,7,0,9,0,3,2,0,4,6] [11] [] t157748 = true := by
  decide +kernel
def t157747 : CertTree := (.conflictDup 0 3 6 9)
theorem t157747_ok : checkTreeNode 11 72 12 [1,7,9,0,0,3,2,11,4,6] [] [] t157747 = true := by
  decide +kernel
def t157746 : CertTree := (.conflictDup 1 3 4 7)
theorem t157746_ok : checkTreeNode 11 72 12 [1,7,9,0,11,3,2,0,4,6] [] [] t157746 = true := by
  decide +kernel
def t157745 : CertTree := (.branch false t188277 [(4,t188278),(7,t188279)])
theorem t157745_ok : checkTreeNode 11 72 12 [1,7,9,11,0,3,2,0,4,6] [] [] t157745 = true := by
  dsimp only [t157745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188277_ok,t188278_ok,t188279_ok]
  decide +kernel
def t157744 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t157744_ok : checkTreeNode 11 72 12 [1,7,9,0,0,3,2,0,4,6] [11] [] t157744 = true := by
  decide +kernel
def t157743 : CertTree := (.branch false t188274 [(4,t188275),(7,t188276)])
theorem t157743_ok : checkTreeNode 11 72 12 [1,8,6,10,0,3,2,0,4,7] [] [] t157743 = true := by
  dsimp only [t157743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188274_ok,t188275_ok,t188276_ok]
  decide +kernel
def t157742 : CertTree := (.conflictDup 1 4 6 10)
theorem t157742_ok : checkTreeNode 11 72 12 [1,6,10,9,0,3,2,11,4,8] [] [] t157742 = true := by
  decide +kernel
def t157741 : CertTree := (.conflictDup 1 3 4 7)
theorem t157741_ok : checkTreeNode 11 72 12 [1,6,10,9,11,3,2,0,4,8] [] [] t157741 = true := by
  decide +kernel
def t157740 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157740_ok : checkTreeNode 11 72 12 [1,6,10,9,0,3,2,0,4,8] [11] [] t157740 = true := by
  decide +kernel
def t157739 : CertTree := (.conflictDup 1 3 7 9)
theorem t157739_ok : checkTreeNode 11 72 12 [1,6,9,10,0,3,2,11,4,8] [] [] t157739 = true := by
  decide +kernel
def t157738 : CertTree := (.conflictDup 0 3 4 7)
theorem t157738_ok : checkTreeNode 11 72 12 [1,6,9,10,11,3,2,0,4,8] [] [] t157738 = true := by
  decide +kernel
def t157737 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157737_ok : checkTreeNode 11 72 12 [1,6,9,10,0,3,2,0,4,8] [11] [] t157737 = true := by
  decide +kernel
def t120782 : CertTree := (.branch false t157760 [(2,t157761),(4,t157762),(7,t157763)])
theorem t120782_ok : checkTreeNode 11 72 11 [1,8,0,7,0,3,2,0,4,6] [] [] t120782 = true := by
  dsimp only [t120782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157760_ok,t157761_ok,t157762_ok,t157763_ok]
  decide +kernel
def t120781 : CertTree := (.branch false t157756 [(3,t157757),(4,t157758),(7,t157759)])
theorem t120781_ok : checkTreeNode 11 72 11 [1,8,7,0,0,3,2,0,4,6] [] [] t120781 = true := by
  dsimp only [t120781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157756_ok,t157757_ok,t157758_ok,t157759_ok]
  decide +kernel
def t120780 : CertTree := (.branch false t157752 [(2,t157753),(3,t157754),(7,t157755)])
theorem t120780_ok : checkTreeNode 11 72 11 [1,7,0,0,9,3,2,0,4,6] [] [] t120780 = true := by
  dsimp only [t120780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157752_ok,t157753_ok,t157754_ok,t157755_ok]
  decide +kernel
def t120779 : CertTree := (.branch false t157748 [(2,t157749),(4,t157750),(7,t157751)])
theorem t120779_ok : checkTreeNode 11 72 11 [1,7,0,9,0,3,2,0,4,6] [] [] t120779 = true := by
  dsimp only [t120779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157748_ok,t157749_ok,t157750_ok,t157751_ok]
  decide +kernel
def t120778 : CertTree := (.branch false t157744 [(3,t157745),(4,t157746),(7,t157747)])
theorem t120778_ok : checkTreeNode 11 72 11 [1,7,9,0,0,3,2,0,4,6] [] [] t120778 = true := by
  dsimp only [t120778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157744_ok,t157745_ok,t157746_ok,t157747_ok]
  decide +kernel
def t120777 : CertTree := (.conflictDup 1 3 7 9)
theorem t120777_ok : checkTreeNode 11 72 11 [1,8,6,0,0,3,2,10,4,7] [] [] t120777 = true := by
  decide +kernel
def t120776 : CertTree := (.conflictDup 0 3 4 7)
theorem t120776_ok : checkTreeNode 11 72 11 [1,8,6,0,10,3,2,0,4,7] [] [] t120776 = true := by
  decide +kernel
def t120775 : CertTree := (.advance 8 10 t157743)
theorem t120775_ok : checkTreeNode 11 72 11 [1,8,6,10,0,3,2,0,4,7] [] [] t120775 = true := by
  dsimp only [t120775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157743_ok]
  decide +kernel
def t120774 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t120774_ok : checkTreeNode 11 72 11 [1,8,6,0,0,3,2,0,4,7] [10] [] t120774 = true := by
  decide +kernel
def t120773 : CertTree := (.conflictDup 6 8 8 10)
theorem t120773_ok : checkTreeNode 11 72 11 [1,6,0,9,0,3,2,10,4,8] [] [] t120773 = true := by
  decide +kernel
def t120772 : CertTree := (.dual 10005 [(541,p 0x15290714830a4144a083c718838c2),(270,p 0xa948389418420a2c418820c2)] [])
theorem t120772_ok : checkTreeNode 11 72 11 [1,6,0,9,10,3,2,0,4,8] [] [] t120772 = true := by
  decide +kernel
def t120771 : CertTree := (.branch false t157740 [(4,t157741),(7,t157742)])
theorem t120771_ok : checkTreeNode 11 72 11 [1,6,10,9,0,3,2,0,4,8] [] [] t120771 = true := by
  dsimp only [t120771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157740_ok,t157741_ok,t157742_ok]
  decide +kernel
def t120770 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120770_ok : checkTreeNode 11 72 11 [1,6,0,9,0,3,2,0,4,8] [10] [] t120770 = true := by
  decide +kernel
def t120769 : CertTree := (.conflictDup 6 8 8 10)
theorem t120769_ok : checkTreeNode 11 72 11 [1,6,9,0,0,3,2,10,4,8] [] [] t120769 = true := by
  decide +kernel
def t120768 : CertTree := (.conflictDup 1 3 4 7)
theorem t120768_ok : checkTreeNode 11 72 11 [1,6,9,0,10,3,2,0,4,8] [] [] t120768 = true := by
  decide +kernel
def t120767 : CertTree := (.branch false t157737 [(4,t157738),(7,t157739)])
theorem t120767_ok : checkTreeNode 11 72 11 [1,6,9,10,0,3,2,0,4,8] [] [] t120767 = true := by
  dsimp only [t120767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157737_ok,t157738_ok,t157739_ok]
  decide +kernel
def t120766 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t120766_ok : checkTreeNode 11 72 11 [1,6,9,0,0,3,2,0,4,8] [10] [] t120766 = true := by
  decide +kernel
def t82240 : CertTree := (.advance 8 10 t120782)
theorem t82240_ok : checkTreeNode 11 72 10 [1,8,0,7,0,3,2,0,4,6] [] [] t82240 = true := by
  dsimp only [t82240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120782_ok]
  decide +kernel
def t82239 : CertTree := (.conflictDup 2 4 6 9)
theorem t82239_ok : checkTreeNode 11 72 10 [1,0,7,8,0,3,2,9,4,6] [] [] t82239 = true := by
  decide +kernel
def t82238 : CertTree := (.dual 10000 [(909,p 0x54a41c520c2505122082),(2273,p 0xa1082)] [])
theorem t82238_ok : checkTreeNode 11 72 10 [1,0,7,8,9,3,2,0,4,6] [] [] t82238 = true := by
  decide +kernel
def t82237 : CertTree := (.conflictDup 0 2 8 10)
theorem t82237_ok : checkTreeNode 11 72 10 [1,9,7,8,0,3,2,0,4,6] [] [] t82237 = true := by
  decide +kernel
def t82236 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82236_ok : checkTreeNode 11 72 10 [1,0,7,8,0,3,2,0,4,6] [9] [] t82236 = true := by
  decide +kernel
def t82235 : CertTree := (.advance 8 10 t120781)
theorem t82235_ok : checkTreeNode 11 72 10 [1,8,7,0,0,3,2,0,4,6] [] [] t82235 = true := by
  dsimp only [t82235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120781_ok]
  decide +kernel
def t82234 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t82234_ok : checkTreeNode 11 72 10 [1,7,0,0,0,3,2,9,4,6] [] [] t82234 = true := by
  decide +kernel
def t82233 : CertTree := (.advance 8 10 t120780)
theorem t82233_ok : checkTreeNode 11 72 10 [1,7,0,0,9,3,2,0,4,6] [] [] t82233 = true := by
  dsimp only [t82233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120780_ok]
  decide +kernel
def t82232 : CertTree := (.advance 8 10 t120779)
theorem t82232_ok : checkTreeNode 11 72 10 [1,7,0,9,0,3,2,0,4,6] [] [] t82232 = true := by
  dsimp only [t82232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120779_ok]
  decide +kernel
def t82231 : CertTree := (.advance 8 10 t120778)
theorem t82231_ok : checkTreeNode 11 72 10 [1,7,9,0,0,3,2,0,4,6] [] [] t82231 = true := by
  dsimp only [t82231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120778_ok]
  decide +kernel
def t82230 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t82230_ok : checkTreeNode 11 72 10 [1,7,0,0,0,3,2,0,4,6] [9] [] t82230 = true := by
  decide +kernel
def t82229 : CertTree := (.branch false t120774 [(3,t120775),(4,t120776),(7,t120777)])
theorem t82229_ok : checkTreeNode 11 72 10 [1,8,6,0,0,3,2,0,4,7] [] [] t82229 = true := by
  dsimp only [t82229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120774_ok,t120775_ok,t120776_ok,t120777_ok]
  decide +kernel
def t82228 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t82228_ok : checkTreeNode 11 72 10 [1,6,0,0,0,3,2,9,4,8] [] [] t82228 = true := by
  decide +kernel
def t82227 : CertTree := (.conflictDup 4 6 8 10)
theorem t82227_ok : checkTreeNode 11 72 10 [1,6,0,0,9,3,2,0,4,8] [] [] t82227 = true := by
  decide +kernel
def t82226 : CertTree := (.branch false t120770 [(2,t120771),(4,t120772),(7,t120773)])
theorem t82226_ok : checkTreeNode 11 72 10 [1,6,0,9,0,3,2,0,4,8] [] [] t82226 = true := by
  dsimp only [t82226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120770_ok,t120771_ok,t120772_ok,t120773_ok]
  decide +kernel
def t82225 : CertTree := (.branch false t120766 [(3,t120767),(4,t120768),(7,t120769)])
theorem t82225_ok : checkTreeNode 11 72 10 [1,6,9,0,0,3,2,0,4,8] [] [] t82225 = true := by
  dsimp only [t82225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120766_ok,t120767_ok,t120768_ok,t120769_ok]
  decide +kernel
def t82224 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t82224_ok : checkTreeNode 11 72 10 [1,6,0,0,0,3,2,0,4,8] [9] [] t82224 = true := by
  decide +kernel
def t48416 : CertTree := (.conflictDup 6 8 8 10)
theorem t48416_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,2,8,4,6] [] [] t48416 = true := by
  decide +kernel
def t48415 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828941079e3882),(1000,p 0xa1082)] [])
theorem t48415_ok : checkTreeNode 11 72 9 [1,0,0,7,8,3,2,0,4,6] [] [] t48415 = true := by
  decide +kernel
def t48414 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48414_ok : checkTreeNode 11 72 9 [1,0,8,7,0,3,2,0,4,6] [] [] t48414 = true := by
  decide +kernel
def t48413 : CertTree := (.advance 0 2 t82240)
theorem t48413_ok : checkTreeNode 11 72 9 [1,8,0,7,0,3,2,0,4,6] [] [] t48413 = true := by
  dsimp only [t48413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82240_ok]
  decide +kernel
def t48412 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t48412_ok : checkTreeNode 11 72 9 [1,0,0,7,0,3,2,0,4,6] [8] [] t48412 = true := by
  decide +kernel
def t48411 : CertTree := (.conflictDup 6 8 8 10)
theorem t48411_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,2,8,4,6] [] [] t48411 = true := by
  decide +kernel
def t48410 : CertTree := (.dual 10000 [(909,p 0x2a520e290612828f1c83122082),(909,p 0x10840a1082),(1364,p 0xa1082)] [])
theorem t48410_ok : checkTreeNode 11 72 9 [1,0,7,0,8,3,2,0,4,6] [] [] t48410 = true := by
  decide +kernel
def t48409 : CertTree := (.branch false t82236 [(1,t82237),(4,t82238),(7,t82239)])
theorem t48409_ok : checkTreeNode 11 72 9 [1,0,7,8,0,3,2,0,4,6] [] [] t48409 = true := by
  dsimp only [t48409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82236_ok,t82237_ok,t82238_ok,t82239_ok]
  decide +kernel
def t48408 : CertTree := (.advance 0 2 t82235)
theorem t48408_ok : checkTreeNode 11 72 9 [1,8,7,0,0,3,2,0,4,6] [] [] t48408 = true := by
  dsimp only [t48408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82235_ok]
  decide +kernel
def t48407 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48407_ok : checkTreeNode 11 72 9 [1,0,7,0,0,3,2,0,4,6] [8] [] t48407 = true := by
  decide +kernel
def t48406 : CertTree := (.branch false t82230 [(2,t82231),(3,t82232),(4,t82233),(7,t82234)])
theorem t48406_ok : checkTreeNode 11 72 9 [1,7,0,0,0,3,2,0,4,6] [] [] t48406 = true := by
  dsimp only [t48406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82230_ok,t82231_ok,t82232_ok,t82233_ok,t82234_ok]
  decide +kernel
def t48405 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t48405_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,2,8,4,7] [] [] t48405 = true := by
  decide +kernel
def t48404 : CertTree := (.conflictDup 4 6 8 10)
theorem t48404_ok : checkTreeNode 11 72 9 [1,0,6,0,8,3,2,0,4,7] [] [] t48404 = true := by
  decide +kernel
def t48403 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48403_ok : checkTreeNode 11 72 9 [1,0,6,8,0,3,2,0,4,7] [] [] t48403 = true := by
  decide +kernel
def t48402 : CertTree := (.advance 0 2 t82229)
theorem t48402_ok : checkTreeNode 11 72 9 [1,8,6,0,0,3,2,0,4,7] [] [] t48402 = true := by
  dsimp only [t48402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82229_ok]
  decide +kernel
def t48401 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48401_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,2,0,4,7] [8] [] t48401 = true := by
  decide +kernel
def t48400 : CertTree := (.branch false t82224 [(2,t82225),(3,t82226),(4,t82227),(7,t82228)])
theorem t48400_ok : checkTreeNode 11 72 9 [1,6,0,0,0,3,2,0,4,8] [] [] t48400 = true := by
  dsimp only [t48400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82224_ok,t82225_ok,t82226_ok,t82227_ok,t82228_ok]
  decide +kernel
def t48399 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t48399_ok : checkTreeNode 11 72 9 [1,6,0,0,0,3,2,8,4,0] [] [] t48399 = true := by
  decide +kernel
def t48398 : CertTree := (.dual 10003 [(246,p 0x1529492a520e29061282913c718838c2),(656,p 0x1529492a520e250610828f2c418820c2),(573,p 0x54a52489083891c318818c2)] [])
theorem t48398_ok : checkTreeNode 11 72 9 [1,6,0,0,8,3,2,0,4,0] [] [] t48398 = true := by
  decide +kernel
def t48397 : CertTree := (.dual 10002 [(833,p 0x1529492a4a0e25061e394824418820c2),(834,p 0x152949264a0e21061e394824418820c2)] [])
theorem t48397_ok : checkTreeNode 11 72 9 [1,6,0,8,0,3,2,0,4,0] [] [] t48397 = true := by
  decide +kernel
def t48396 : CertTree := (.dual 68 [(1,p 0x1529492a520e29062678e41872083902),(5,p 0x1529492a520e29062278c41842082102),(1,p 0x1529492a4a0e25061e78841842082102)] [])
theorem t48396_ok : checkTreeNode 11 72 9 [1,6,8,0,0,3,2,0,4,0] [] [] t48396 = true := by
  decide +kernel
def t48395 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t48395_ok : checkTreeNode 11 72 9 [1,6,0,0,0,3,2,0,4,0] [8] [] t48395 = true := by
  decide +kernel
def t48394 : CertTree := (.conflictDup 5 8 8 10)
theorem t48394_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,2,8,7,6] [] [] t48394 = true := by
  decide +kernel
def t48393 : CertTree := (.conflictDup 4 7 8 10)
theorem t48393_ok : checkTreeNode 11 72 9 [1,0,4,0,8,3,2,0,7,6] [] [] t48393 = true := by
  decide +kernel
def t48392 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48392_ok : checkTreeNode 11 72 9 [1,0,4,8,0,3,2,0,7,6] [] [] t48392 = true := by
  decide +kernel
def t48391 : CertTree := (.conflictDup 0 3 8 10)
theorem t48391_ok : checkTreeNode 11 72 9 [1,8,4,0,0,3,2,0,7,6] [] [] t48391 = true := by
  decide +kernel
def t48390 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48390_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,2,0,7,6] [8] [] t48390 = true := by
  decide +kernel
def t48389 : CertTree := (.conflictDup 5 8 8 10)
theorem t48389_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,2,8,6,7] [] [] t48389 = true := by
  decide +kernel
def t48388 : CertTree := (.conflictDup 4 7 8 10)
theorem t48388_ok : checkTreeNode 11 72 9 [1,0,4,0,8,3,2,0,6,7] [] [] t48388 = true := by
  decide +kernel
def t48387 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0xa1082)] [])
theorem t48387_ok : checkTreeNode 11 72 9 [1,0,4,8,0,3,2,0,6,7] [] [] t48387 = true := by
  decide +kernel
def t48386 : CertTree := (.conflictDup 0 3 8 10)
theorem t48386_ok : checkTreeNode 11 72 9 [1,8,4,0,0,3,2,0,6,7] [] [] t48386 = true := by
  decide +kernel
def t48385 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48385_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,2,0,6,7] [8] [] t48385 = true := by
  decide +kernel
def t24442 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t24442_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,2,7,4,6] [] [] t24442 = true := by
  decide +kernel
def t24441 : CertTree := (.conflictDup 4 6 8 10)
theorem t24441_ok : checkTreeNode 11 72 8 [1,0,0,0,7,3,2,0,4,6] [] [] t24441 = true := by
  decide +kernel
def t24440 : CertTree := (.branch false t48412 [(1,t48413),(2,t48414),(4,t48415),(7,t48416)])
theorem t24440_ok : checkTreeNode 11 72 8 [1,0,0,7,0,3,2,0,4,6] [] [] t24440 = true := by
  dsimp only [t24440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48412_ok,t48413_ok,t48414_ok,t48415_ok,t48416_ok]
  decide +kernel
def t24439 : CertTree := (.branch false t48407 [(1,t48408),(3,t48409),(4,t48410),(7,t48411)])
theorem t24439_ok : checkTreeNode 11 72 8 [1,0,7,0,0,3,2,0,4,6] [] [] t24439 = true := by
  dsimp only [t24439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48407_ok,t48408_ok,t48409_ok,t48410_ok,t48411_ok]
  decide +kernel
def t24438 : CertTree := (.advance 0 2 t48406)
theorem t24438_ok : checkTreeNode 11 72 8 [1,7,0,0,0,3,2,0,4,6] [] [] t24438 = true := by
  dsimp only [t24438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48406_ok]
  decide +kernel
def t24437 : CertTree := (.dual 30 [(1,p 0xa94838a41889e6962882),(2,p 0xa94838841879a5922082),(2,p 0xa42069638e1882),(1,p 0xb10840a1082)] [])
theorem t24437_ok : checkTreeNode 11 72 8 [1,0,0,0,0,3,2,0,4,6] [7] [] t24437 = true := by
  decide +kernel
def t24436 : CertTree := (.branch false t48401 [(1,t48402),(3,t48403),(4,t48404),(7,t48405)])
theorem t24436_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,2,0,4,7] [] [] t24436 = true := by
  dsimp only [t24436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48401_ok,t48402_ok,t48403_ok,t48404_ok,t48405_ok]
  decide +kernel
def t24435 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24435_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,2,7,4,0] [] [] t24435 = true := by
  decide +kernel
def t24434 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t24434_ok : checkTreeNode 11 72 8 [1,0,6,0,7,3,2,0,4,0] [] [] t24434 = true := by
  decide +kernel
def t24433 : CertTree := (.dual 10001 [(159,p 0x1529492a520e29061e39481ca31e3882),(952,p 0x1529492a520e29061e394818a3122082),(1111,p 0x294a0a1082),(2857,p 0x5294)] [])
theorem t24433_ok : checkTreeNode 11 72 8 [1,0,6,7,0,3,2,0,4,0] [] [] t24433 = true := by
  decide +kernel
def t24432 : CertTree := (.dual 10000 [(909,p 0x1529492a520e29062678e41842082102),(909,p 0xa5282108),(4546,p 0x5294)] [])
theorem t24432_ok : checkTreeNode 11 72 8 [1,7,6,0,0,3,2,0,4,0] [] [] t24432 = true := by
  decide +kernel
def t24431 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24431_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,2,0,4,0] [7] [] t24431 = true := by
  decide +kernel
def t24430 : CertTree := (.branch false t48395 [(2,t48396),(3,t48397),(4,t48398),(7,t48399),(9,t48400)])
theorem t24430_ok : checkTreeNode 11 72 8 [1,6,0,0,0,3,2,0,4,0] [] [] t24430 = true := by
  dsimp only [t24430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48395_ok,t48396_ok,t48397_ok,t48398_ok,t48399_ok,t48400_ok]
  decide +kernel
def t24429 : CertTree := (.branch false t48390 [(1,t48391),(3,t48392),(4,t48393),(7,t48394)])
theorem t24429_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,2,0,7,6] [] [] t24429 = true := by
  dsimp only [t24429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48390_ok,t48391_ok,t48392_ok,t48393_ok,t48394_ok]
  decide +kernel
def t24428 : CertTree := (.dual 5001 [(469,p 0xa94940a49c524c44f1883122082),(156,p 0xa94940a49c524c44b1083122082)] [])
theorem t24428_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,2,7,0,6] [] [] t24428 = true := by
  decide +kernel
def t24427 : CertTree := (.dual 10004 [(81,p 0xaaa520e290614828f1c831e3882),(645,p 0xaaa520e290612828f1c83162882),(968,p 0xaa2420e10840e1882)] [])
theorem t24427_ok : checkTreeNode 11 72 8 [1,0,4,0,7,3,2,0,0,6] [] [] t24427 = true := by
  decide +kernel
def t24426 : CertTree := (.dual 25 [(1,p 0xaaa520e29061e39481ca3122082),(1,p 0xaaa520e29061e394818a3122082),(1,p 0xaaa4a0e25061e394818a3122082),(3,p 0x25290a1082)] [])
theorem t24426_ok : checkTreeNode 11 72 8 [1,0,4,7,0,3,2,0,0,6] [] [] t24426 = true := by
  decide +kernel
def t24425 : CertTree := (.dual 8 [(1,p 0x2a89083884187922106),(1,p 0x2a89083884186922106),(1,p 0x5484206922106),(1,p 0x5484205922106)] [])
theorem t24425_ok : checkTreeNode 11 72 8 [1,7,4,0,0,3,2,0,0,6] [] [] t24425 = true := by
  decide +kernel
def t24424 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t24424_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,2,0,0,6] [7] [] t24424 = true := by
  decide +kernel
def t24423 : CertTree := (.branch false t48385 [(1,t48386),(3,t48387),(4,t48388),(7,t48389)])
theorem t24423_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,2,0,6,7] [] [] t24423 = true := by
  dsimp only [t24423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48385_ok,t48386_ok,t48387_ok,t48388_ok,t48389_ok]
  decide +kernel
def t24422 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24422_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,2,7,6,0] [] [] t24422 = true := by
  decide +kernel
def t24421 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t24421_ok : checkTreeNode 11 72 8 [1,0,4,0,7,3,2,0,6,0] [] [] t24421 = true := by
  decide +kernel
def t24420 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e394814a3162082),(666,p 0x1529492a520e21061e394814a3122082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t24420_ok : checkTreeNode 11 72 8 [1,0,4,7,0,3,2,0,6,0] [] [] t24420 = true := by
  decide +kernel
def t24419 : CertTree := (.dual 10000 [(909,p 0x1529492a520e29062678e41842082102),(909,p 0xa5282108),(4546,p 0x5294)] [])
theorem t24419_ok : checkTreeNode 11 72 8 [1,7,4,0,0,3,2,0,6,0] [] [] t24419 = true := by
  decide +kernel
def t24418 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t24418_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,2,0,6,0] [7] [] t24418 = true := by
  decide +kernel
def t9772 : CertTree := (.branch false t24437 [(1,t24438),(2,t24439),(3,t24440),(4,t24441),(7,t24442)])
theorem t9772_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,2,0,4,6] [] [] t9772 = true := by
  dsimp only [t9772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24437_ok,t24438_ok,t24439_ok,t24440_ok,t24441_ok,t24442_ok]
  decide +kernel
def t9771 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9771_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,2,6,4,0] [] [] t9771 = true := by
  decide +kernel
def t9770 : CertTree := (.dual 9998 [(637,p 0x2a529254a41c520c29051e79a3082),(196,p 0x2a529254a41c520c29051e38e1882),(294,p 0x1529491238a1082),(834,p 0x54a52438a1082),(294,p 0x1529490a1082)] [])
theorem t9770_ok : checkTreeNode 11 72 7 [1,0,0,0,6,3,2,0,4,0] [] [] t9770 = true := by
  decide +kernel
def t9769 : CertTree := (.dual 10008 [(152,p 0x2a529254a41c520c4c829079e3882),(909,p 0x2a529254a41c520c3c72906922082),(454,p 0xa52838a1082),(909,p 0x294a0a1082)] [])
theorem t9769_ok : checkTreeNode 11 72 7 [1,0,0,6,0,3,2,0,4,0] [] [] t9769 = true := by
  decide +kernel
def t9768 : CertTree := (.branch false t24431 [(1,t24432),(3,t24433),(4,t24434),(7,t24435),(9,t24436)])
theorem t9768_ok : checkTreeNode 11 72 7 [1,0,6,0,0,3,2,0,4,0] [] [] t9768 = true := by
  dsimp only [t9768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24431_ok,t24432_ok,t24433_ok,t24434_ok,t24435_ok,t24436_ok]
  decide +kernel
def t9767 : CertTree := (.advance 0 2 t24430)
theorem t9767_ok : checkTreeNode 11 72 7 [1,6,0,0,0,3,2,0,4,0] [] [] t9767 = true := by
  dsimp only [t9767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24430_ok]
  decide +kernel
def t9766 : CertTree := (.dual 30 [(1,p 0x54a524a94838a41889e6962882),(2,p 0x54a524a94838841879a5922082),(2,p 0xa94a48a42069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t9766_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,2,0,4,0] [6] [] t9766 = true := by
  decide +kernel
def t9765 : CertTree := (.branch false t24424 [(1,t24425),(3,t24426),(4,t24427),(7,t24428),(8,t24429)])
theorem t9765_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,2,0,0,6] [] [] t9765 = true := by
  dsimp only [t9765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24424_ok,t24425_ok,t24426_ok,t24427_ok,t24428_ok,t24429_ok]
  decide +kernel
def t9764 : CertTree := (.branch false t24418 [(1,t24419),(3,t24420),(4,t24421),(7,t24422),(9,t24423)])
theorem t9764_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,2,0,6,0] [] [] t9764 = true := by
  dsimp only [t9764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24418_ok,t24419_ok,t24420_ok,t24421_ok,t24422_ok,t24423_ok]
  decide +kernel
def t9763 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t9763_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,2,6,0,0] [] [] t9763 = true := by
  decide +kernel
def t9762 : CertTree := (.dual 10000 [(714,p 0x2aaaa520e290614828f1c831a3082),(715,p 0x55525080e1882),(3571,p 0x5294)] [])
theorem t9762_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,2,0,0,0] [] [] t9762 = true := by
  decide +kernel
def t9761 : CertTree := (.dual 10001 [(159,p 0x2aaaa520e29061e39481ca31e3882),(952,p 0x2aaaa520e29061e394818a3122082),(1111,p 0x1525290a1082),(2857,p 0x5294)] [])
theorem t9761_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,2,0,0,0] [] [] t9761 = true := by
  decide +kernel
def t9760 : CertTree := (.dual 10005 [(556,p 0x2aaaa520e29062278e41862082102),(1111,p 0x15553210710830f24420c2104),(4444,p 0x5294)] [])
theorem t9760_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,2,0,0,0] [] [] t9760 = true := by
  decide +kernel
def t9759 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t9759_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,2,0,0,0] [6] [] t9759 = true := by
  decide +kernel
def t3022 : CertTree := (.branch false t9766 [(1,t9767),(2,t9768),(3,t9769),(4,t9770),(7,t9771),(9,t9772)])
theorem t3022_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,2,0,4,0] [] [] t3022 = true := by
  dsimp only [t3022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9766_ok,t9767_ok,t9768_ok,t9769_ok,t9770_ok,t9771_ok,t9772_ok]
  decide +kernel
def t3021 : CertTree := (.branch false t9759 [(1,t9760),(3,t9761),(4,t9762),(7,t9763),(8,t9764),(9,t9765)])
theorem t3021_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,2,0,0,0] [] [] t3021 = true := by
  dsimp only [t3021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9759_ok,t9760_ok,t9761_ok,t9762_ok,t9763_ok,t9764_ok,t9765_ok]
  decide +kernel
def t660 : CertTree := (.dual 30 [(1,p 0xa94a49529072a89e6962882),(2,p 0xa94a49529072279a5922082),(2,p 0x2a529229081e69638e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t660_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,2,0,3,0] [4] [] t660 = true := by
  decide +kernel
def t650 : CertTree := (.advance 5 7 t3022)
theorem t650_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,2,0,4,0] [] [] t650 = true := by
  dsimp only [t650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3022_ok]
  decide +kernel
def t649 : CertTree := (.dual 10000 [(227,p 0x555292814938a4988a26962882),(455,p 0x555292814938a4988a24922082),(227,p 0x555292814938a49889e4922082),(341,p 0x555292814938a49889a48e1882),(682,p 0x294a1238e1882)] [])
theorem t649_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,2,4,0,0] [] [] t649 = true := by
  decide +kernel
def t648 : CertTree := (.dual 10000 [(476,p 0x55554a41c520c29051e79a3082),(238,p 0x55554a41c4a0c25051e68e1882),(238,p 0x5554c941c420c21051a48e1882),(477,p 0x55521081238e1882),(238,p 0x2a525210840a1082),(476,p 0x1529290a1082),(3333,p 0x5294)] [])
theorem t648_ok : checkTreeNode 11 72 5 [1,0,0,0,4,3,2,0,0,0] [] [] t648 = true := by
  decide +kernel
def t647 : CertTree := (.dual 16 [(1,p 0x55554a41c520c3c72906922082),(1,p 0x55554941c4a0c3c72906922082),(2,p 0x1525290a1082),(6,p 0x5294)] [])
theorem t647_ok : checkTreeNode 11 72 5 [1,0,0,4,0,3,2,0,0,0] [] [] t647 = true := by
  decide +kernel
def t646 : CertTree := (.advance 5 7 t3021)
theorem t646_ok : checkTreeNode 11 72 5 [1,0,4,0,0,3,2,0,0,0] [] [] t646 = true := by
  dsimp only [t646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3021_ok]
  decide +kernel
end Pure11L72
