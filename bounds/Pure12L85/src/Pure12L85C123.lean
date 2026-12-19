import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210911 : CertTree := (.conflictDup 4 7 7 9)
theorem t210911_ok : checkTreeNode 12 85 17 [2,5,0,9,1,13,6,16,4,8,3] [] [] t210911 = true := by
  decide +kernel
def t210910 : CertTree := (.conflictDup 0 3 3 6)
theorem t210910_ok : checkTreeNode 12 85 17 [2,5,16,9,1,13,6,0,4,8,3] [] [] t210910 = true := by
  decide +kernel
def t210909 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210909_ok : checkTreeNode 12 85 17 [2,5,0,9,1,13,6,0,4,8,3] [16] [] t210909 = true := by
  decide +kernel
def t210167 : CertTree := (.branch false t210909 [(2,t210910),(7,t210911)])
theorem t210167_ok : checkTreeNode 12 85 16 [2,5,0,9,1,13,6,0,4,8,3] [] [] t210167 = true := by
  dsimp only [t210167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210909_ok,t210910_ok,t210911_ok]
  decide +kernel
def t207881 : CertTree := (.advance 8 11 t210167)
theorem t207881_ok : checkTreeNode 12 85 15 [2,5,0,9,1,13,6,0,4,8,3] [] [] t207881 = true := by
  dsimp only [t207881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210167_ok]
  decide +kernel
def t201226 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t201226_ok : checkTreeNode 12 85 14 [2,5,0,9,1,0,6,13,4,8,3] [] [] t201226 = true := by
  decide +kernel
def t201225 : CertTree := (.advance 4 6 t207881)
theorem t201225_ok : checkTreeNode 12 85 14 [2,5,0,9,1,13,6,0,4,8,3] [] [] t201225 = true := by
  dsimp only [t201225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207881_ok]
  decide +kernel
def t201224 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t201224_ok : checkTreeNode 12 85 14 [2,5,13,9,1,0,6,0,4,8,3] [] [] t201224 = true := by
  decide +kernel
def t201223 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t201223_ok : checkTreeNode 12 85 14 [2,5,0,9,1,0,6,0,4,8,3] [13] [] t201223 = true := by
  decide +kernel
def t185685 : CertTree := (.branch false t201223 [(2,t201224),(5,t201225),(7,t201226)])
theorem t185685_ok : checkTreeNode 12 85 13 [2,5,0,9,1,0,6,0,4,8,3] [] [] t185685 = true := by
  dsimp only [t185685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201223_ok,t201224_ok,t201225_ok,t201226_ok]
  decide +kernel
def t156870 : CertTree := (.advance 8 10 t185685)
theorem t156870_ok : checkTreeNode 12 85 12 [2,5,0,9,1,0,6,0,4,8,3] [] [] t156870 = true := by
  dsimp only [t156870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185685_ok]
  decide +kernel
def t116893 : CertTree := (.advance 9 11 t156870)
theorem t116893_ok : checkTreeNode 12 85 11 [2,5,0,9,1,0,6,0,4,8,3] [] [] t116893 = true := by
  dsimp only [t116893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156870_ok]
  decide +kernel
def t116892 : CertTree := (.conflictDup 1 3 7 9)
theorem t116892_ok : checkTreeNode 12 85 11 [2,5,9,0,1,0,6,10,4,8,3] [] [] t116892 = true := by
  decide +kernel
def t116891 : CertTree := (.conflictDup 4 6 9 11)
theorem t116891_ok : checkTreeNode 12 85 11 [2,5,9,0,1,10,6,0,4,8,3] [] [] t116891 = true := by
  decide +kernel
def t116890 : CertTree := (.conflictDup 3 5 9 11)
theorem t116890_ok : checkTreeNode 12 85 11 [2,5,9,10,1,0,6,0,4,8,3] [] [] t116890 = true := by
  decide +kernel
def t116889 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116889_ok : checkTreeNode 12 85 11 [2,5,9,0,1,0,6,0,4,8,3] [10] [] t116889 = true := by
  decide +kernel
def t77836 : CertTree := (.conflictDup 6 8 8 11)
theorem t77836_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,9,4,7,3] [] [] t77836 = true := by
  decide +kernel
def t77835 : CertTree := (.conflictDup 4 6 9 11)
theorem t77835_ok : checkTreeNode 12 85 10 [2,6,0,0,1,9,5,0,4,7,3] [] [] t77835 = true := by
  decide +kernel
def t77834 : CertTree := (.conflictDup 3 5 9 11)
theorem t77834_ok : checkTreeNode 12 85 10 [2,6,0,9,1,0,5,0,4,7,3] [] [] t77834 = true := by
  decide +kernel
def t77833 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t77833_ok : checkTreeNode 12 85 10 [2,6,9,0,1,0,5,0,4,7,3] [] [] t77833 = true := by
  decide +kernel
def t77832 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77832_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,5,0,4,7,3] [9] [] t77832 = true := by
  decide +kernel
def t77831 : CertTree := (.conflictDup 6 8 8 11)
theorem t77831_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,6,9,4,8,3] [] [] t77831 = true := by
  decide +kernel
def t77830 : CertTree := (.conflictDup 5 7 8 11)
theorem t77830_ok : checkTreeNode 12 85 10 [2,5,0,0,1,9,6,0,4,8,3] [] [] t77830 = true := by
  decide +kernel
def t77829 : CertTree := (.advance 3 5 t116893)
theorem t77829_ok : checkTreeNode 12 85 10 [2,5,0,9,1,0,6,0,4,8,3] [] [] t77829 = true := by
  dsimp only [t77829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116893_ok]
  decide +kernel
def t77828 : CertTree := (.branch false t116889 [(3,t116890),(5,t116891),(7,t116892)])
theorem t77828_ok : checkTreeNode 12 85 10 [2,5,9,0,1,0,6,0,4,8,3] [] [] t77828 = true := by
  dsimp only [t77828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116889_ok,t116890_ok,t116891_ok,t116892_ok]
  decide +kernel
def t77827 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77827_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,6,0,4,8,3] [9] [] t77827 = true := by
  decide +kernel
def t42214 : CertTree := (.branch false t77832 [(2,t77833),(3,t77834),(5,t77835),(7,t77836)])
theorem t42214_ok : checkTreeNode 12 85 9 [2,6,0,0,1,0,5,0,4,7,3] [] [] t42214 = true := by
  dsimp only [t42214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77832_ok,t77833_ok,t77834_ok,t77835_ok,t77836_ok]
  decide +kernel
def t42213 : CertTree := (.branch false t77827 [(2,t77828),(3,t77829),(5,t77830),(7,t77831)])
theorem t42213_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,6,0,4,8,3] [] [] t42213 = true := by
  dsimp only [t42213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77827_ok,t77828_ok,t77829_ok,t77830_ok,t77831_ok]
  decide +kernel
def t42212 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42212_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,6,8,4,0,3] [] [] t42212 = true := by
  decide +kernel
def t42211 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42211_ok : checkTreeNode 12 85 9 [2,5,0,0,1,8,6,0,4,0,3] [] [] t42211 = true := by
  decide +kernel
def t42210 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e4c9314398834618828c2),(1,p 0x172d492e4a0e44831439882c518828c2),(6,p 0x5294)] [])
theorem t42210_ok : checkTreeNode 12 85 9 [2,5,0,8,1,0,6,0,4,0,3] [] [] t42210 = true := by
  decide +kernel
def t42209 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t42209_ok : checkTreeNode 12 85 9 [2,5,8,0,1,0,6,0,4,0,3] [] [] t42209 = true := by
  decide +kernel
def t42208 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42208_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,6,0,4,0,3] [8] [] t42208 = true := by
  decide +kernel
def t42207 : CertTree := (.conflictDup 1 3 9 11)
theorem t42207_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,0,0,4,8,3] [] [] t42207 = true := by
  decide +kernel
def t42206 : CertTree := (.dual 10000 [(263,p 0x172d4916a4174c931468c41852082902),(263,p 0x172d4916a4134c931468c41852082902),(263,p 0x172d4916a4134c931468a41852082902),(1185,p 0xb96a4913463142908)] [])
theorem t42206_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,0,8,4,0,3] [] [] t42206 = true := by
  decide +kernel
def t42205 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t42205_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,8,0,4,0,3] [] [] t42205 = true := by
  decide +kernel
def t42204 : CertTree := (.dual 9998 [(508,p 0x172d492ea92730939478c41862083102),(170,p 0x172d492e990730839468c41852082902),(847,p 0x172d492678e73073942908),(678,p 0x1729492639ce)] [])
theorem t42204_ok : checkTreeNode 12 85 9 [2,5,6,0,1,8,0,0,4,0,3] [] [] t42204 = true := by
  decide +kernel
def t42203 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t42203_ok : checkTreeNode 12 85 9 [2,5,6,8,1,0,0,0,4,0,3] [] [] t42203 = true := by
  decide +kernel
def t42202 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t42202_ok : checkTreeNode 12 85 9 [2,5,6,0,1,0,0,0,4,0,3] [8] [] t42202 = true := by
  decide +kernel
def t21064 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t21064_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,6,7,4,5,3] [] [] t21064 = true := by
  decide +kernel
def t21063 : CertTree := (.conflictDup 4 6 9 11)
theorem t21063_ok : checkTreeNode 12 85 8 [2,0,0,0,1,7,6,0,4,5,3] [] [] t21063 = true := by
  decide +kernel
def t21062 : CertTree := (.conflictDup 3 5 9 11)
theorem t21062_ok : checkTreeNode 12 85 8 [2,0,0,7,1,0,6,0,4,5,3] [] [] t21062 = true := by
  decide +kernel
def t21061 : CertTree := (.dual 16 [(3,p 0x5c841c78e628b14830e1882),(1,p 0x842078e628b14830e1882)] [])
theorem t21061_ok : checkTreeNode 12 85 8 [2,0,7,0,1,0,6,0,4,5,3] [] [] t21061 = true := by
  decide +kernel
def t21060 : CertTree := (.conflictDup 0 2 8 10)
theorem t21060_ok : checkTreeNode 12 85 8 [2,7,0,0,1,0,6,0,4,5,3] [] [] t21060 = true := by
  decide +kernel
def t21059 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21059_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,6,0,4,5,3] [7] [] t21059 = true := by
  decide +kernel
def t21058 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t21058_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,5,7,4,6,3] [] [] t21058 = true := by
  decide +kernel
def t21057 : CertTree := (.conflictDup 4 7 8 11)
theorem t21057_ok : checkTreeNode 12 85 8 [2,0,0,0,1,7,5,0,4,6,3] [] [] t21057 = true := by
  decide +kernel
def t21056 : CertTree := (.dual 5000 [(284,p 0x5cb41c99062873106962882),(199,p 0x5cb41c88e62873106962882),(85,p 0x842078e628731048a1082),(57,p 0x18c60a1082)] [])
theorem t21056_ok : checkTreeNode 12 85 8 [2,0,0,7,1,0,5,0,4,6,3] [] [] t21056 = true := by
  decide +kernel
def t21055 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t21055_ok : checkTreeNode 12 85 8 [2,0,7,0,1,0,5,0,4,6,3] [] [] t21055 = true := by
  decide +kernel
def t21054 : CertTree := (.conflictDup 0 2 9 11)
theorem t21054_ok : checkTreeNode 12 85 8 [2,7,0,0,1,0,5,0,4,6,3] [] [] t21054 = true := by
  decide +kernel
def t21053 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21053_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,5,0,4,6,3] [7] [] t21053 = true := by
  decide +kernel
def t21052 : CertTree := (.advance 0 2 t42214)
theorem t21052_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,5,0,4,7,3] [] [] t21052 = true := by
  dsimp only [t21052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42214_ok]
  decide +kernel
def t21051 : CertTree := (.dual 42 [(3,p 0x172d4916a40b51c992628f34518828c2),(1,p 0x172d4916a40a51c890628d2c518828c2),(1,p 0x2d4a1a318a1c318818c2)] [])
theorem t21051_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,5,7,4,0,3] [] [] t21051 = true := by
  decide +kernel
def t21050 : CertTree := (.conflictDup 0 2 4 6)
theorem t21050_ok : checkTreeNode 12 85 8 [2,6,0,0,1,7,5,0,4,0,3] [] [] t21050 = true := by
  decide +kernel
def t21049 : CertTree := (.conflictDup 0 2 3 5)
theorem t21049_ok : checkTreeNode 12 85 8 [2,6,0,7,1,0,5,0,4,0,3] [] [] t21049 = true := by
  decide +kernel
def t21048 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21048_ok : checkTreeNode 12 85 8 [2,6,7,0,1,0,5,0,4,0,3] [] [] t21048 = true := by
  decide +kernel
def t21047 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21047_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,5,0,4,0,3] [7] [] t21047 = true := by
  decide +kernel
def t21046 : CertTree := (.conflictDup 1 3 8 10)
theorem t21046_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,0,0,4,7,3] [] [] t21046 = true := by
  decide +kernel
def t21045 : CertTree := (.conflictDup 1 3 7 9)
theorem t21045_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,0,7,4,0,3] [] [] t21045 = true := by
  decide +kernel
def t21044 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21044_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,7,0,4,0,3] [] [] t21044 = true := by
  decide +kernel
def t21043 : CertTree := (.conflictDup 0 2 4 6)
theorem t21043_ok : checkTreeNode 12 85 8 [2,6,5,0,1,7,0,0,4,0,3] [] [] t21043 = true := by
  decide +kernel
def t21042 : CertTree := (.conflictDup 0 2 3 5)
theorem t21042_ok : checkTreeNode 12 85 8 [2,6,5,7,1,0,0,0,4,0,3] [] [] t21042 = true := by
  decide +kernel
def t21041 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t21041_ok : checkTreeNode 12 85 8 [2,6,5,0,1,0,0,0,4,0,3] [7] [] t21041 = true := by
  decide +kernel
def t21040 : CertTree := (.branch false t42208 [(2,t42209),(3,t42210),(5,t42211),(7,t42212),(9,t42213)])
theorem t21040_ok : checkTreeNode 12 85 8 [2,5,0,0,1,0,6,0,4,0,3] [] [] t21040 = true := by
  dsimp only [t21040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42208_ok,t42209_ok,t42210_ok,t42211_ok,t42212_ok,t42213_ok]
  decide +kernel
def t21039 : CertTree := (.branch false t42202 [(3,t42203),(5,t42204),(6,t42205),(7,t42206),(9,t42207)])
theorem t21039_ok : checkTreeNode 12 85 8 [2,5,6,0,1,0,0,0,4,0,3] [] [] t21039 = true := by
  dsimp only [t21039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42202_ok,t42203_ok,t42204_ok,t42205_ok,t42206_ok,t42207_ok]
  decide +kernel
def t9989 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t9989_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,6,4,5,3] [] [] t9989 = true := by
  decide +kernel
def t9988 : CertTree := (.branch false t21059 [(1,t21060),(2,t21061),(3,t21062),(5,t21063),(7,t21064)])
theorem t9988_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,6,0,4,5,3] [] [] t9988 = true := by
  dsimp only [t9988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21059_ok,t21060_ok,t21061_ok,t21062_ok,t21063_ok,t21064_ok]
  decide +kernel
def t9987 : CertTree := (.dual 10001 [(196,p 0xbae59cc2ce51e79a3082),(441,p 0xba639cc1ce51a58e1882),(638,p 0xa9e39cc1ce51a58e1882),(441,p 0xa9e39cc1ce51638e1882),(245,p 0x99e39cc1ce51638e1882),(490,p 0x2239ce10840a1082)] [])
theorem t9987_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,0,0,4,5,3] [] [] t9987 = true := by
  decide +kernel
def t9986 : CertTree := (.dual 10002 [(531,p 0xbae99062873106962882),(439,p 0xba688e62873106962882),(151,p 0xa9e68c628631048a1082),(34,p 0x2679a318a18c40a1082),(19,p 0x2279a318a18c40a1082),(546,p 0x44f18c60a1082),(20,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t9986_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,0,0,4,5,3] [] [] t9986 = true := by
  decide +kernel
def t9985 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t9985_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,0,0,4,5,3] [] [] t9985 = true := by
  decide +kernel
def t9984 : CertTree := (.conflictDup 0 2 9 11)
theorem t9984_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,0,0,4,5,3] [] [] t9984 = true := by
  decide +kernel
def t9983 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9983_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,0,4,5,3] [6] [] t9983 = true := by
  decide +kernel
def t9982 : CertTree := (.branch false t21053 [(1,t21054),(2,t21055),(3,t21056),(5,t21057),(7,t21058)])
theorem t9982_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,0,4,6,3] [] [] t9982 = true := by
  dsimp only [t9982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21053_ok,t21054_ok,t21055_ok,t21056_ok,t21057_ok,t21058_ok]
  decide +kernel
def t9981 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t9981_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,6,4,0,3] [] [] t9981 = true := by
  decide +kernel
def t9980 : CertTree := (.dual 9998 [(294,p 0x2e5a925cb41c520c29052279a3082),(294,p 0x2e5a925ca41c4a0c25051e69a3082),(294,p 0xb96a49321071a38e1882),(294,p 0x2e5a9225081a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t9980_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,5,0,4,0,3] [] [] t9980 = true := by
  decide +kernel
def t9979 : CertTree := (.dual 9998 [(188,p 0x2e5a925cb41c99062873107962882),(601,p 0x2e5a925cb41c99062873106962882),(188,p 0x2e5a9254941c89062873106962882),(38,p 0x5cb52478e628731038a1082)] [])
theorem t9979_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,5,0,4,0,3] [] [] t9979 = true := by
  decide +kernel
def t9978 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t9978_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,5,0,4,0,3] [] [] t9978 = true := by
  decide +kernel
def t9977 : CertTree := (.branch false t21047 [(2,t21048),(3,t21049),(5,t21050),(7,t21051),(9,t21052)])
theorem t9977_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,5,0,4,0,3] [] [] t9977 = true := by
  dsimp only [t9977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21047_ok,t21048_ok,t21049_ok,t21050_ok,t21051_ok,t21052_ok]
  decide +kernel
def t9976 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9976_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,5,0,4,0,3] [6] [] t9976 = true := by
  decide +kernel
def t9975 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t9975_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,0,4,6,3] [] [] t9975 = true := by
  decide +kernel
def t9974 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t9974_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,6,4,0,3] [] [] t9974 = true := by
  decide +kernel
def t9973 : CertTree := (.dual 9999 [(333,p 0x2e5a925cb41c990628f1883162882),(667,p 0x2e5a9254941c78e628b14830e1882),(833,p 0x2e5a924c841c78e628b14830e1882),(167,p 0xb96a49321071e398a14840e1882)] [])
theorem t9973_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,6,0,4,0,3] [] [] t9973 = true := by
  decide +kernel
def t9972 : CertTree := (.dual 10004 [(40,p 0x2e5a925d72ce616728f1c831a3082),(39,p 0x2e5a925d724e612728f1c831a3082),(477,p 0x2e5a925d324e612728d1883162882),(476,p 0x2e5a925d11ce60e728d14830e1882),(873,p 0xb96a4933c739839ca14840e1882)] [])
theorem t9972_ok : checkTreeNode 12 85 7 [2,0,5,0,1,6,0,0,4,0,3] [] [] t9972 = true := by
  decide +kernel
def t9971 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t9971_ok : checkTreeNode 12 85 7 [2,0,5,6,1,0,0,0,4,0,3] [] [] t9971 = true := by
  decide +kernel
def t9970 : CertTree := (.branch false t21041 [(3,t21042),(5,t21043),(6,t21044),(7,t21045),(9,t21046)])
theorem t9970_ok : checkTreeNode 12 85 7 [2,6,5,0,1,0,0,0,4,0,3] [] [] t9970 = true := by
  dsimp only [t9970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21041_ok,t21042_ok,t21043_ok,t21044_ok,t21045_ok,t21046_ok]
  decide +kernel
def t9969 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t9969_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,0,4,0,3] [6] [] t9969 = true := by
  decide +kernel
def t9968 : CertTree := (.dual 4 [(1,p 0x99e68c628b1c318818c2),(1,p 0x133cd18c51618c6),(2,p 0x39ce)] [])
theorem t9968_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,0,4,6,3] [] [] t9968 = true := by
  decide +kernel
def t9967 : CertTree := (.dual 10002 [(714,p 0x2e5a922d482e992628d34518828c2),(179,p 0x2e5a922d482688e628d2c418820c2),(536,p 0x2e5a922d482268c628d1c318818c2)] [])
theorem t9967_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,6,4,0,3] [] [] t9967 = true := by
  decide +kernel
def t9966 : CertTree := (.advance 0 2 t21040)
theorem t9966_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,6,0,4,0,3] [] [] t9966 = true := by
  dsimp only [t9966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21040_ok]
  decide +kernel
def t9965 : CertTree := (.conflictDup 0 2 4 6)
theorem t9965_ok : checkTreeNode 12 85 7 [2,5,0,0,1,6,0,0,4,0,3] [] [] t9965 = true := by
  decide +kernel
def t9964 : CertTree := (.conflictDup 0 2 3 5)
theorem t9964_ok : checkTreeNode 12 85 7 [2,5,0,6,1,0,0,0,4,0,3] [] [] t9964 = true := by
  decide +kernel
def t9963 : CertTree := (.advance 0 2 t21039)
theorem t9963_ok : checkTreeNode 12 85 7 [2,5,6,0,1,0,0,0,4,0,3] [] [] t9963 = true := by
  dsimp only [t9963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21039_ok]
  decide +kernel
def t9962 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t9962_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,0,4,0,3] [6] [] t9962 = true := by
  decide +kernel
def t4011 : CertTree := (.branch false t9983 [(1,t9984),(2,t9985),(3,t9986),(5,t9987),(6,t9988),(7,t9989)])
theorem t4011_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,4,5,3] [] [] t4011 = true := by
  dsimp only [t4011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9983_ok,t9984_ok,t9985_ok,t9986_ok,t9987_ok,t9988_ok,t9989_ok]
  decide +kernel
def t4010 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t4010_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,5,4,0,3] [] [] t4010 = true := by
  decide +kernel
def t4009 : CertTree := (.branch false t9976 [(1,t9977),(2,t9978),(3,t9979),(5,t9980),(7,t9981),(9,t9982)])
theorem t4009_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,5,0,4,0,3] [] [] t4009 = true := by
  dsimp only [t4009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9976_ok,t9977_ok,t9978_ok,t9979_ok,t9980_ok,t9981_ok,t9982_ok]
  decide +kernel
def t4008 : CertTree := (.dual 10000 [(465,p 0x5cb524baa49cc24e51e69a3082),(233,p 0x5cb524ba639cc1ce51a58e1882),(232,p 0x5cb524ba639cc1ce51a38e1882),(233,p 0x5cb524a9e39cc1ce51a38e1882),(77,p 0x5cb52499e39cc1ce51a38e1882),(504,p 0x5cb52499e39cc1ce51638e1882),(78,p 0xb96a4931ce71638a1082),(38,p 0x2e5a924c739c38a1082)] [])
theorem t4008_ok : checkTreeNode 12 85 6 [2,0,0,0,1,5,0,0,4,0,3] [] [] t4008 = true := by
  decide +kernel
def t4007 : CertTree := (.dual 10002 [(531,p 0x5cb524bae99062873106962882),(439,p 0x5cb524ba688e62873106962882),(151,p 0x5cb524a9e68c628631048a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t4007_ok : checkTreeNode 12 85 6 [2,0,0,5,1,0,0,0,4,0,3] [] [] t4007 = true := by
  decide +kernel
def t4006 : CertTree := (.branch false t9969 [(1,t9970),(3,t9971),(5,t9972),(6,t9973),(7,t9974),(9,t9975)])
theorem t4006_ok : checkTreeNode 12 85 6 [2,0,5,0,1,0,0,0,4,0,3] [] [] t4006 = true := by
  dsimp only [t4006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9969_ok,t9970_ok,t9971_ok,t9972_ok,t9973_ok,t9974_ok,t9975_ok]
  decide +kernel
def t4005 : CertTree := (.branch false t9962 [(2,t9963),(3,t9964),(5,t9965),(6,t9966),(7,t9967),(9,t9968)])
theorem t4005_ok : checkTreeNode 12 85 6 [2,5,0,0,1,0,0,0,4,0,3] [] [] t4005 = true := by
  dsimp only [t4005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9962_ok,t9963_ok,t9964_ok,t9965_ok,t9966_ok,t9967_ok,t9968_ok]
  decide +kernel
def t4004 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t4004_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,4,0,3] [5] [] t4004 = true := by
  decide +kernel
def t1376 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e6962882),(1,p 0x175d74d11cc51a5922082),(2,p 0x175d74511cc51a4922082),(3,p 0x175d144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1376_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,0,0,0,0,2] [4] [] t1376 = true := by
  decide +kernel
def t1338 : CertTree := (.branch false t4004 [(1,t4005),(2,t4006),(3,t4007),(5,t4008),(6,t4009),(7,t4010),(9,t4011)])
theorem t1338_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,4,0,3] [] [] t1338 = true := by
  dsimp only [t1338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4004_ok,t4005_ok,t4006_ok,t4007_ok,t4008_ok,t4009_ok,t4010_ok,t4011_ok]
  decide +kernel
end Pure12L85
