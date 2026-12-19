import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203997 : CertTree := (.conflictDup 1 4 8 11)
theorem t203997_ok : checkTreeNode 12 85 15 [1,3,5,14,10,6,11,12,7,13,2] [] [] t203997 = true := by
  decide +kernel
def t203996 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t203996_ok : checkTreeNode 12 85 15 [1,3,5,0,10,6,11,12,7,13,2] [14] [] t203996 = true := by
  decide +kernel
def t192154 : CertTree := (.conflictDup 6 8 8 11)
theorem t192154_ok : checkTreeNode 12 85 14 [1,3,5,0,11,6,10,12,7,13,2] [] [] t192154 = true := by
  decide +kernel
def t192153 : CertTree := (.conflictDup 2 5 6 9)
theorem t192153_ok : checkTreeNode 12 85 14 [1,3,5,13,11,6,10,12,7,0,2] [] [] t192153 = true := by
  decide +kernel
def t192152 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192152_ok : checkTreeNode 12 85 14 [1,3,5,0,11,6,10,12,7,0,2] [13] [] t192152 = true := by
  decide +kernel
def t192151 : CertTree := (.branch false t203996 [(3,t203997)])
theorem t192151_ok : checkTreeNode 12 85 14 [1,3,5,0,10,6,11,12,7,13,2] [] [] t192151 = true := by
  dsimp only [t192151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203996_ok,t203997_ok]
  decide +kernel
def t192150 : CertTree := (.conflictDup 3 5 6 8)
theorem t192150_ok : checkTreeNode 12 85 14 [1,3,5,13,10,6,11,12,7,0,2] [] [] t192150 = true := by
  decide +kernel
def t192149 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192149_ok : checkTreeNode 12 85 14 [1,3,5,0,10,6,11,12,7,0,2] [13] [] t192149 = true := by
  decide +kernel
def t168327 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t168327_ok : checkTreeNode 12 85 13 [1,3,5,0,11,7,0,6,10,12,2] [] [] t168327 = true := by
  decide +kernel
def t168326 : CertTree := (.conflictDup 4 6 6 8)
theorem t168326_ok : checkTreeNode 12 85 13 [1,3,5,0,11,7,12,6,10,0,2] [] [] t168326 = true := by
  decide +kernel
def t168325 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c839839ca)] [])
theorem t168325_ok : checkTreeNode 12 85 13 [1,3,5,12,11,7,0,6,10,0,2] [] [] t168325 = true := by
  decide +kernel
def t168324 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t168324_ok : checkTreeNode 12 85 13 [1,3,5,0,11,7,0,6,10,0,2] [12] [] t168324 = true := by
  decide +kernel
def t168323 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t168323_ok : checkTreeNode 12 85 13 [1,3,5,0,11,6,10,0,7,12,2] [] [] t168323 = true := by
  decide +kernel
def t168322 : CertTree := (.branch false t192152 [(3,t192153),(9,t192154)])
theorem t168322_ok : checkTreeNode 12 85 13 [1,3,5,0,11,6,10,12,7,0,2] [] [] t168322 = true := by
  dsimp only [t168322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192152_ok,t192153_ok,t192154_ok]
  decide +kernel
def t168321 : CertTree := (.conflictDup 2 4 4 6)
theorem t168321_ok : checkTreeNode 12 85 13 [1,3,5,12,11,6,10,0,7,0,2] [] [] t168321 = true := by
  decide +kernel
def t168320 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t168320_ok : checkTreeNode 12 85 13 [1,3,5,0,11,6,10,0,7,0,2] [12] [] t168320 = true := by
  decide +kernel
def t168319 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t168319_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,0,11,7,12,2] [] [] t168319 = true := by
  decide +kernel
def t168318 : CertTree := (.conflictDup 5 7 7 9)
theorem t168318_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,12,11,7,0,2] [] [] t168318 = true := by
  decide +kernel
def t168317 : CertTree := (.dual 9700 [(241,p 0x172d4916a41320e60e728739039c6),(964,p 0x5cb5245a904c839839ca),(60,p 0x5cb52452904c839839ca),(181,p 0x2e5a9244839839ca),(120,p 0x172d492239cc),(121,p 0x2d4a2239cc)] [])
theorem t168317_ok : checkTreeNode 12 85 13 [1,3,5,12,10,6,0,11,7,0,2] [] [] t168317 = true := by
  decide +kernel
def t168316 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t168316_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,0,11,7,0,2] [12] [] t168316 = true := by
  decide +kernel
def t168315 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t168315_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,11,0,7,12,2] [] [] t168315 = true := by
  decide +kernel
def t168314 : CertTree := (.branch false t192149 [(3,t192150),(9,t192151)])
theorem t168314_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,11,12,7,0,2] [] [] t168314 = true := by
  dsimp only [t168314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192149_ok,t192150_ok,t192151_ok]
  decide +kernel
def t168313 : CertTree := (.conflictDup 2 4 5 7)
theorem t168313_ok : checkTreeNode 12 85 13 [1,3,5,12,10,6,11,0,7,0,2] [] [] t168313 = true := by
  decide +kernel
def t168312 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t168312_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,11,0,7,0,2] [12] [] t168312 = true := by
  decide +kernel
def t168311 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t168311_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,0,7,11,12,2] [] [] t168311 = true := by
  decide +kernel
def t168310 : CertTree := (.conflictDup 5 7 7 9)
theorem t168310_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,12,7,11,0,2] [] [] t168310 = true := by
  decide +kernel
def t168309 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t168309_ok : checkTreeNode 12 85 13 [1,3,5,12,10,6,0,7,11,0,2] [] [] t168309 = true := by
  decide +kernel
def t168308 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t168308_ok : checkTreeNode 12 85 13 [1,3,5,0,10,6,0,7,11,0,2] [12] [] t168308 = true := by
  decide +kernel
def t132864 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t132864_ok : checkTreeNode 12 85 12 [1,3,5,0,0,7,0,6,10,11,2] [] [] t132864 = true := by
  decide +kernel
def t132863 : CertTree := (.dual 2 [(1,p 0xb5286922106)] [])
theorem t132863_ok : checkTreeNode 12 85 12 [1,3,5,0,0,7,11,6,10,0,2] [] [] t132863 = true := by
  decide +kernel
def t132862 : CertTree := (.branch false t168324 [(3,t168325),(6,t168326),(9,t168327)])
theorem t132862_ok : checkTreeNode 12 85 12 [1,3,5,0,11,7,0,6,10,0,2] [] [] t132862 = true := by
  dsimp only [t132862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168324_ok,t168325_ok,t168326_ok,t168327_ok]
  decide +kernel
def t132861 : CertTree := (.conflictDup 2 4 7 9)
theorem t132861_ok : checkTreeNode 12 85 12 [1,3,5,11,0,7,0,6,10,0,2] [] [] t132861 = true := by
  decide +kernel
def t132860 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t132860_ok : checkTreeNode 12 85 12 [1,3,5,0,0,7,0,6,10,0,2] [11] [] t132860 = true := by
  decide +kernel
def t132859 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t132859_ok : checkTreeNode 12 85 12 [1,3,5,0,10,7,0,6,0,11,2] [] [] t132859 = true := by
  decide +kernel
def t132858 : CertTree := (.conflictDup 4 6 7 9)
theorem t132858_ok : checkTreeNode 12 85 12 [1,3,5,0,10,7,0,6,11,0,2] [] [] t132858 = true := by
  decide +kernel
def t132857 : CertTree := (.conflictDup 4 6 6 8)
theorem t132857_ok : checkTreeNode 12 85 12 [1,3,5,0,10,7,11,6,0,0,2] [] [] t132857 = true := by
  decide +kernel
def t132856 : CertTree := (.dual 10000 [(241,p 0x2eb96941320e60e728739039c6),(964,p 0xbae5a504c839839ca),(60,p 0xbae52504c839839ca),(181,p 0xbae4a5044839839ca),(120,p 0x172d292239cc),(121,p 0x1725292239cc)] [])
theorem t132856_ok : checkTreeNode 12 85 12 [1,3,5,11,10,7,0,6,0,0,2] [] [] t132856 = true := by
  decide +kernel
def t132855 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t132855_ok : checkTreeNode 12 85 12 [1,3,5,0,10,7,0,6,0,0,2] [11] [] t132855 = true := by
  decide +kernel
def t132854 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t132854_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,0,10,7,11,2] [] [] t132854 = true := by
  decide +kernel
def t132853 : CertTree := (.conflictDup 5 7 7 9)
theorem t132853_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,11,10,7,0,2] [] [] t132853 = true := by
  decide +kernel
def t132852 : CertTree := (.conflictDup 4 6 7 9)
theorem t132852_ok : checkTreeNode 12 85 12 [1,3,5,0,11,6,0,10,7,0,2] [] [] t132852 = true := by
  decide +kernel
def t132851 : CertTree := (.dual 4 [(1,p 0xb96a4911ce61a2948)] [])
theorem t132851_ok : checkTreeNode 12 85 12 [1,3,5,11,0,6,0,10,7,0,2] [] [] t132851 = true := by
  decide +kernel
def t132850 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t132850_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,0,10,7,0,2] [11] [] t132850 = true := by
  decide +kernel
def t132849 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t132849_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,10,0,7,11,2] [] [] t132849 = true := by
  decide +kernel
def t132848 : CertTree := (.dual 4 [(1,p 0x172d491a48841842082102)] [])
theorem t132848_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,10,11,7,0,2] [] [] t132848 = true := by
  decide +kernel
def t132847 : CertTree := (.branch false t168320 [(3,t168321),(7,t168322),(9,t168323)])
theorem t132847_ok : checkTreeNode 12 85 12 [1,3,5,0,11,6,10,0,7,0,2] [] [] t132847 = true := by
  dsimp only [t132847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168320_ok,t168321_ok,t168322_ok,t168323_ok]
  decide +kernel
def t132846 : CertTree := (.conflictDup 2 4 5 7)
theorem t132846_ok : checkTreeNode 12 85 12 [1,3,5,11,0,6,10,0,7,0,2] [] [] t132846 = true := by
  decide +kernel
def t132845 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t132845_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,10,0,7,0,2] [11] [] t132845 = true := by
  decide +kernel
def t132844 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t132844_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,0,0,7,11,2] [] [] t132844 = true := by
  decide +kernel
def t132843 : CertTree := (.branch false t168316 [(3,t168317),(6,t168318),(9,t168319)])
theorem t132843_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,0,11,7,0,2] [] [] t132843 = true := by
  dsimp only [t132843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168316_ok,t168317_ok,t168318_ok,t168319_ok]
  decide +kernel
def t132842 : CertTree := (.branch false t168312 [(3,t168313),(7,t168314),(9,t168315)])
theorem t132842_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,11,0,7,0,2] [] [] t132842 = true := by
  dsimp only [t132842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168312_ok,t168313_ok,t168314_ok,t168315_ok]
  decide +kernel
def t132841 : CertTree := (.conflictDup 2 4 4 6)
theorem t132841_ok : checkTreeNode 12 85 12 [1,3,5,11,10,6,0,0,7,0,2] [] [] t132841 = true := by
  decide +kernel
def t132840 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t132840_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,0,0,7,0,2] [11] [] t132840 = true := by
  decide +kernel
def t132839 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t132839_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,0,7,10,11,2] [] [] t132839 = true := by
  decide +kernel
def t132838 : CertTree := (.conflictDup 5 7 7 9)
theorem t132838_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,11,7,10,0,2] [] [] t132838 = true := by
  decide +kernel
def t132837 : CertTree := (.conflictDup 4 6 7 9)
theorem t132837_ok : checkTreeNode 12 85 12 [1,3,5,0,11,6,0,7,10,0,2] [] [] t132837 = true := by
  decide +kernel
def t132836 : CertTree := (.dual 4 [(1,p 0xb96a4911ce61a2948)] [])
theorem t132836_ok : checkTreeNode 12 85 12 [1,3,5,11,0,6,0,7,10,0,2] [] [] t132836 = true := by
  decide +kernel
def t132835 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t132835_ok : checkTreeNode 12 85 12 [1,3,5,0,0,6,0,7,10,0,2] [11] [] t132835 = true := by
  decide +kernel
def t132834 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t132834_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,0,7,0,11,2] [] [] t132834 = true := by
  decide +kernel
def t132833 : CertTree := (.branch false t168308 [(3,t168309),(6,t168310),(9,t168311)])
theorem t132833_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,0,7,11,0,2] [] [] t132833 = true := by
  dsimp only [t132833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168308_ok,t168309_ok,t168310_ok,t168311_ok]
  decide +kernel
def t132832 : CertTree := (.dual 2 [(1,p 0x5d32528122106)] [])
theorem t132832_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,11,7,0,0,2] [] [] t132832 = true := by
  decide +kernel
def t132831 : CertTree := (.conflictDup 2 4 4 6)
theorem t132831_ok : checkTreeNode 12 85 12 [1,3,5,11,10,6,0,7,0,0,2] [] [] t132831 = true := by
  decide +kernel
def t132830 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t132830_ok : checkTreeNode 12 85 12 [1,3,5,0,10,6,0,7,0,0,2] [11] [] t132830 = true := by
  decide +kernel
def t94291 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t94291_ok : checkTreeNode 12 85 11 [1,3,5,0,0,7,0,6,0,10,2] [] [] t94291 = true := by
  decide +kernel
def t94290 : CertTree := (.branch false t132860 [(3,t132861),(4,t132862),(6,t132863),(9,t132864)])
theorem t94290_ok : checkTreeNode 12 85 11 [1,3,5,0,0,7,0,6,10,0,2] [] [] t94290 = true := by
  dsimp only [t94290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132860_ok,t132861_ok,t132862_ok,t132863_ok,t132864_ok]
  decide +kernel
def t94289 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t94289_ok : checkTreeNode 12 85 11 [1,3,5,0,0,7,10,6,0,0,2] [] [] t94289 = true := by
  decide +kernel
def t94288 : CertTree := (.branch false t132855 [(3,t132856),(6,t132857),(8,t132858),(9,t132859)])
theorem t94288_ok : checkTreeNode 12 85 11 [1,3,5,0,10,7,0,6,0,0,2] [] [] t94288 = true := by
  dsimp only [t94288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132855_ok,t132856_ok,t132857_ok,t132858_ok,t132859_ok]
  decide +kernel
def t94287 : CertTree := (.dual 4 [(1,p 0x2e99294111ce61a2948),(1,p 0xb92948739c294a)] [])
theorem t94287_ok : checkTreeNode 12 85 11 [1,3,5,10,0,7,0,6,0,0,2] [] [] t94287 = true := by
  decide +kernel
def t94286 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t94286_ok : checkTreeNode 12 85 11 [1,3,5,0,0,7,0,6,0,0,2] [10] [] t94286 = true := by
  decide +kernel
def t94285 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t94285_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,0,0,7,10,2] [] [] t94285 = true := by
  decide +kernel
def t94284 : CertTree := (.branch false t132850 [(3,t132851),(4,t132852),(6,t132853),(9,t132854)])
theorem t94284_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,0,10,7,0,2] [] [] t94284 = true := by
  dsimp only [t94284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132850_ok,t132851_ok,t132852_ok,t132853_ok,t132854_ok]
  decide +kernel
def t94283 : CertTree := (.branch false t132845 [(3,t132846),(4,t132847),(7,t132848),(9,t132849)])
theorem t94283_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,10,0,7,0,2] [] [] t94283 = true := by
  dsimp only [t94283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132845_ok,t132846_ok,t132847_ok,t132848_ok,t132849_ok]
  decide +kernel
def t94282 : CertTree := (.branch false t132840 [(3,t132841),(6,t132842),(7,t132843),(9,t132844)])
theorem t94282_ok : checkTreeNode 12 85 11 [1,3,5,0,10,6,0,0,7,0,2] [] [] t94282 = true := by
  dsimp only [t94282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132840_ok,t132841_ok,t132842_ok,t132843_ok,t132844_ok]
  decide +kernel
def t94281 : CertTree := (.dual 3 [(1,p 0x2e52924d11ce61a2948)] [])
theorem t94281_ok : checkTreeNode 12 85 11 [1,3,5,10,0,6,0,0,7,0,2] [] [] t94281 = true := by
  decide +kernel
def t94280 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t94280_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,0,0,7,0,2] [10] [] t94280 = true := by
  decide +kernel
def t94279 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t94279_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,0,7,0,10,2] [] [] t94279 = true := by
  decide +kernel
def t94278 : CertTree := (.branch false t132835 [(3,t132836),(4,t132837),(6,t132838),(9,t132839)])
theorem t94278_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,0,7,10,0,2] [] [] t94278 = true := by
  dsimp only [t94278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132835_ok,t132836_ok,t132837_ok,t132838_ok,t132839_ok]
  decide +kernel
def t94277 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t94277_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,10,7,0,0,2] [] [] t94277 = true := by
  decide +kernel
def t94276 : CertTree := (.branch false t132830 [(3,t132831),(6,t132832),(8,t132833),(9,t132834)])
theorem t94276_ok : checkTreeNode 12 85 11 [1,3,5,0,10,6,0,7,0,0,2] [] [] t94276 = true := by
  dsimp only [t94276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132830_ok,t132831_ok,t132832_ok,t132833_ok,t132834_ok]
  decide +kernel
def t94275 : CertTree := (.dual 4 [(1,p 0x2e99294111ce61a2948),(1,p 0xb92948739c294a)] [])
theorem t94275_ok : checkTreeNode 12 85 11 [1,3,5,10,0,6,0,7,0,0,2] [] [] t94275 = true := by
  decide +kernel
def t94274 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t94274_ok : checkTreeNode 12 85 11 [1,3,5,0,0,6,0,7,0,0,2] [10] [] t94274 = true := by
  decide +kernel
def t57444 : CertTree := (.branch false t94286 [(3,t94287),(4,t94288),(6,t94289),(8,t94290),(9,t94291)])
theorem t57444_ok : checkTreeNode 12 85 10 [1,3,5,0,0,7,0,6,0,0,2] [] [] t57444 = true := by
  dsimp only [t57444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94286_ok,t94287_ok,t94288_ok,t94289_ok,t94290_ok,t94291_ok]
  decide +kernel
def t57443 : CertTree := (.branch false t94280 [(3,t94281),(4,t94282),(6,t94283),(7,t94284),(9,t94285)])
theorem t57443_ok : checkTreeNode 12 85 10 [1,3,5,0,0,6,0,0,7,0,2] [] [] t57443 = true := by
  dsimp only [t57443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94280_ok,t94281_ok,t94282_ok,t94283_ok,t94284_ok,t94285_ok]
  decide +kernel
def t57442 : CertTree := (.branch false t94274 [(3,t94275),(4,t94276),(6,t94277),(8,t94278),(9,t94279)])
theorem t57442_ok : checkTreeNode 12 85 10 [1,3,5,0,0,6,0,7,0,0,2] [] [] t57442 = true := by
  dsimp only [t57442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94274_ok,t94275_ok,t94276_ok,t94277_ok,t94278_ok,t94279_ok]
  decide +kernel
def t30646 : CertTree := (.advance 0 3 t57444)
theorem t30646_ok : checkTreeNode 12 85 9 [1,3,5,0,0,7,0,6,0,0,2] [] [] t30646 = true := by
  dsimp only [t30646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57444_ok]
  decide +kernel
def t30645 : CertTree := (.advance 0 3 t57443)
theorem t30645_ok : checkTreeNode 12 85 9 [1,3,5,0,0,6,0,0,7,0,2] [] [] t30645 = true := by
  dsimp only [t30645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57443_ok]
  decide +kernel
def t30644 : CertTree := (.advance 0 3 t57442)
theorem t30644_ok : checkTreeNode 12 85 9 [1,3,5,0,0,6,0,7,0,0,2] [] [] t30644 = true := by
  dsimp only [t30644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57442_ok]
  decide +kernel
def t15434 : CertTree := (.conflictDup 0 3 9 11)
theorem t15434_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,0,6,0,7,2] [] [] t15434 = true := by
  decide +kernel
def t15433 : CertTree := (.dual 9998 [(357,p 0x2e5a922d48269a268c41852082902),(714,p 0x2e5a9229482689e58a41842082102),(2143,p 0x2d4a1e6962108),(715,p 0x79a294a)] [])
theorem t15433_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,0,6,7,0,2] [] [] t15433 = true := by
  decide +kernel
def t15432 : CertTree := (.dual 4 [(1,p 0xba64a503cd24420c2104),(1,p 0x174c94a06962108),(1,p 0x294a)] [])
theorem t15432_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,7,6,0,0,2] [] [] t15432 = true := by
  decide +kernel
def t15431 : CertTree := (.advance 1 3 t30646)
theorem t15431_ok : checkTreeNode 12 85 8 [1,3,5,0,0,7,0,6,0,0,2] [] [] t15431 = true := by
  dsimp only [t15431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30646_ok]
  decide +kernel
def t15430 : CertTree := (.dual 10 [(1,p 0x2eb96941344831468a41852082902),(1,p 0x2e4a523c63182108),(2,p 0x1525291e318c)] [])
theorem t15430_ok : checkTreeNode 12 85 8 [1,3,5,0,7,0,0,6,0,0,2] [] [] t15430 = true := by
  decide +kernel
def t15429 : CertTree := (.dual 10000 [(135,p 0x2eb96941345118a40a51852882942),(1216,p 0xbae5a504d13c62902946),(271,p 0x5d325282289a2948),(675,p 0xb52879a294a)] [])
theorem t15429_ok : checkTreeNode 12 85 8 [1,3,5,7,0,0,0,6,0,0,2] [] [] t15429 = true := by
  decide +kernel
def t15428 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a278c41852082902),(1,p 0x5d72d282689e68a41842082102),(2,p 0x5d72d282289e68841842082102),(3,p 0x172d292279a2908),(1,p 0x2d4a1e6962108)] [])
theorem t15428_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,0,6,0,0,2] [7] [] t15428 = true := by
  decide +kernel
def t15427 : CertTree := (.conflictDup 0 3 9 11)
theorem t15427_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,6,0,0,7,2] [] [] t15427 = true := by
  decide +kernel
def t15426 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79e58841842082102),(1666,p 0x16a5084206962108),(1667,p 0x21081a294a)] [])
theorem t15426_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,6,0,7,0,2] [] [] t15426 = true := by
  decide +kernel
def t15425 : CertTree := (.dual 4 [(1,p 0xba64a503cd24420c2104),(1,p 0x174c94a06962108),(1,p 0x294a)] [])
theorem t15425_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,6,7,0,0,2] [] [] t15425 = true := by
  decide +kernel
def t15424 : CertTree := (.dual 10001 [(1667,p 0x2eba6420e21061e58841842082102),(1666,p 0x5d321081a2108),(1667,p 0x264210)] [])
theorem t15424_ok : checkTreeNode 12 85 8 [1,3,5,0,0,7,6,0,0,0,2] [] [] t15424 = true := by
  decide +kernel
def t15423 : CertTree := (.dual 10000 [(833,p 0x2eba64a0e44731458a41852082902),(3334,p 0x2e99084063182108),(2500,p 0x4c8420318c)] [])
theorem t15423_ok : checkTreeNode 12 85 8 [1,3,5,0,7,0,6,0,0,0,2] [] [] t15423 = true := by
  decide +kernel
def t15422 : CertTree := (.dual 10000 [(294,p 0x2ebae5a0e4d11ca40c51852882942),(294,p 0x2ebae5a0e4d11ca40a51852882942),(294,p 0x5d74c841c89a2948),(883,p 0x5d744841c79a2948),(294,p 0x174d121071e294a)] [])
theorem t15422_ok : checkTreeNode 12 85 8 [1,3,5,7,0,0,6,0,0,0,2] [] [] t15422 = true := by
  decide +kernel
def t15421 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a278c41852082902),(1,p 0x5d75c941c89e68a41842082102),(2,p 0x5d75c841c89e68841842082102),(3,p 0x5d744841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t15421_ok : checkTreeNode 12 85 8 [1,3,5,0,0,0,6,0,0,0,2] [7] [] t15421 = true := by
  decide +kernel
def t15420 : CertTree := (.conflictDup 0 3 9 11)
theorem t15420_ok : checkTreeNode 12 85 8 [1,3,5,0,0,6,0,0,0,7,2] [] [] t15420 = true := by
  decide +kernel
def t15419 : CertTree := (.advance 1 3 t30645)
theorem t15419_ok : checkTreeNode 12 85 8 [1,3,5,0,0,6,0,0,7,0,2] [] [] t15419 = true := by
  dsimp only [t15419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30645_ok]
  decide +kernel
def t15418 : CertTree := (.advance 1 3 t30644)
theorem t15418_ok : checkTreeNode 12 85 8 [1,3,5,0,0,6,0,7,0,0,2] [] [] t15418 = true := by
  dsimp only [t15418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30644_ok]
  decide +kernel
def t15417 : CertTree := (.dual 10001 [(1667,p 0x2eba6420e21061e58841842082102),(1666,p 0x5d321081a2108),(1667,p 0x264210)] [])
theorem t15417_ok : checkTreeNode 12 85 8 [1,3,5,0,0,6,7,0,0,0,2] [] [] t15417 = true := by
  decide +kernel
def t15416 : CertTree := (.dual 10005 [(556,p 0x2ebae990730739468c41862083102),(3333,p 0x174d13c73982108),(2778,p 0x264210)] [])
theorem t15416_ok : checkTreeNode 12 85 8 [1,3,5,0,7,6,0,0,0,0,2] [] [] t15416 = true := by
  decide +kernel
def t15415 : CertTree := (.dual 10000 [(64,p 0x2ebae990730f18a40c51852882942),(1019,p 0xbaeba641cc3c62902946),(63,p 0xbae9a641cc3c62902946),(128,p 0x5d74d120e61e2948),(382,p 0x5d74511ce61a2948),(382,p 0x5d344739c314a),(64,p 0x55344739c314a),(382,p 0x529444739c294a)] [])
theorem t15415_ok : checkTreeNode 12 85 8 [1,3,5,7,0,6,0,0,0,0,2] [] [] t15415 = true := by
  decide +kernel
def t15414 : CertTree := (.dual 48 [(2,p 0x5d75d724e62278c41852082902),(1,p 0x5d75d320e61e68a41842082102),(2,p 0x5d75d120e61e68841842082102),(3,p 0x5d74511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t15414_ok : checkTreeNode 12 85 8 [1,3,5,0,0,6,0,0,0,0,2] [7] [] t15414 = true := by
  decide +kernel
def t7200 : CertTree := (.conflictDup 1 3 9 11)
theorem t7200_ok : checkTreeNode 12 85 7 [1,3,5,0,0,0,0,0,0,6,2] [] [] t7200 = true := by
  decide +kernel
def t7199 : CertTree := (.dual 10001 [(1667,p 0x5cb5249a279a58841842082102),(1666,p 0xb52889e6962108),(3334,p 0x2279a294a)] [])
theorem t7199_ok : checkTreeNode 12 85 7 [1,3,5,0,0,0,0,0,6,0,2] [] [] t7199 = true := by
  decide +kernel
def t7198 : CertTree := (.branch false t15428 [(3,t15429),(4,t15430),(5,t15431),(6,t15432),(8,t15433),(9,t15434)])
theorem t7198_ok : checkTreeNode 12 85 7 [1,3,5,0,0,0,0,6,0,0,2] [] [] t7198 = true := by
  dsimp only [t7198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15428_ok,t15429_ok,t15430_ok,t15431_ok,t15432_ok,t15433_ok,t15434_ok]
  decide +kernel
def t7197 : CertTree := (.branch false t15421 [(3,t15422),(4,t15423),(5,t15424),(7,t15425),(8,t15426),(9,t15427)])
theorem t7197_ok : checkTreeNode 12 85 7 [1,3,5,0,0,0,6,0,0,0,2] [] [] t7197 = true := by
  dsimp only [t7197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15421_ok,t15422_ok,t15423_ok,t15424_ok,t15425_ok,t15426_ok,t15427_ok]
  decide +kernel
def t7196 : CertTree := (.branch false t15414 [(3,t15415),(4,t15416),(6,t15417),(7,t15418),(8,t15419),(9,t15420)])
theorem t7196_ok : checkTreeNode 12 85 7 [1,3,5,0,0,6,0,0,0,0,2] [] [] t7196 = true := by
  dsimp only [t7196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15414_ok,t15415_ok,t15416_ok,t15417_ok,t15418_ok,t15419_ok,t15420_ok]
  decide +kernel
def t7195 : CertTree := (.dual 10000 [(385,p 0x5d75d344731468a41852082902),(384,p 0x5d74d344731468a41852082902),(3077,p 0x174d13c63182108),(2308,p 0x2689e318c)] [])
theorem t7195_ok : checkTreeNode 12 85 7 [1,3,5,0,6,0,0,0,0,0,2] [] [] t7195 = true := by
  decide +kernel
def t7194 : CertTree := (.dual 10000 [(64,p 0x5d75d344f18a40c51852882942),(1019,p 0x175d74d13c62902946),(63,p 0x175d34d13c62902946),(128,p 0xbae9a289e2948),(382,p 0xbae8a279a2948),(382,p 0x2e9a279a314a),(64,p 0x2a9a279a314a),(382,p 0x294a2279a294a)] [])
theorem t7194_ok : checkTreeNode 12 85 7 [1,3,5,6,0,0,0,0,0,0,2] [] [] t7194 = true := by
  decide +kernel
def t7193 : CertTree := (.dual 48 [(2,p 0xbaebae9a278c41852082902),(1,p 0xbaeba689e68a41842082102),(2,p 0xbaeba289e68841842082102),(3,p 0xbae8a279a2908),(1,p 0xb52889e6962108)] [])
theorem t7193_ok : checkTreeNode 12 85 7 [1,3,5,0,0,0,0,0,0,0,2] [6] [] t7193 = true := by
  decide +kernel
def t2850 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t2850_ok : checkTreeNode 12 85 6 [1,0,3,5,4,0,0,0,0,0,2] [] [] t2850 = true := by
  decide +kernel
def t2849 : CertTree := (.dual 10001 [(556,p 0x5d75d344831468c41852082902),(555,p 0x5d74d33c731458a41852082902),(1111,p 0xba689e318c),(2222,p 0xaa689e318c)] [])
theorem t2849_ok : checkTreeNode 12 85 6 [1,5,3,0,4,0,0,0,0,0,2] [] [] t2849 = true := by
  decide +kernel
def t2848 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t2848_ok : checkTreeNode 12 85 6 [1,0,3,0,4,0,0,0,0,0,2] [5] [] t2848 = true := by
  decide +kernel
def t2832 : CertTree := (.branch false t7193 [(3,t7194),(4,t7195),(5,t7196),(6,t7197),(7,t7198),(8,t7199),(9,t7200)])
theorem t2832_ok : checkTreeNode 12 85 6 [1,3,5,0,0,0,0,0,0,0,2] [] [] t2832 = true := by
  dsimp only [t2832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7193_ok,t7194_ok,t7195_ok,t7196_ok,t7197_ok,t7198_ok,t7199_ok,t7200_ok]
  decide +kernel
end Pure12L85
