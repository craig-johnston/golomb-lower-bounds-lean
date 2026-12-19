import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228832 : CertTree := (.conflictDup 2 6 6 10)
theorem t228832_ok : checkTreeNode 11 72 17 [1,3,10,11,7,5,16,2,6,9] [] [] t228832 = true := by
  decide +kernel
def t228831 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228831_ok : checkTreeNode 11 72 17 [1,3,10,11,7,5,0,2,6,9] [16] [] t228831 = true := by
  decide +kernel
def t228830 : CertTree := (.conflictDup 0 5 6 10)
theorem t228830_ok : checkTreeNode 11 72 17 [1,3,9,14,6,5,16,2,8,7] [] [] t228830 = true := by
  decide +kernel
def t228829 : CertTree := (.dual 1 [] [])
theorem t228829_ok : checkTreeNode 11 72 17 [1,3,9,14,6,5,0,2,8,7] [16] [] t228829 = true := by
  decide +kernel
def t228828 : CertTree := (.conflictDup 2 6 6 10)
theorem t228828_ok : checkTreeNode 11 72 17 [1,3,10,12,6,5,16,2,7,8] [] [] t228828 = true := by
  decide +kernel
def t228827 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228827_ok : checkTreeNode 11 72 17 [1,3,10,12,6,5,0,2,7,8] [16] [] t228827 = true := by
  decide +kernel
def t226403 : CertTree := (.branch false t228831 [(6,t228832)])
theorem t226403_ok : checkTreeNode 11 72 16 [1,3,10,11,7,5,0,2,6,9] [] [] t226403 = true := by
  dsimp only [t226403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228831_ok,t228832_ok]
  decide +kernel
def t226402 : CertTree := (.branch false t228829 [(6,t228830)])
theorem t226402_ok : checkTreeNode 11 72 16 [1,3,9,14,6,5,0,2,8,7] [] [] t226402 = true := by
  dsimp only [t226402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228829_ok,t228830_ok]
  decide +kernel
def t226401 : CertTree := (.branch false t228827 [(6,t228828)])
theorem t226401_ok : checkTreeNode 11 72 16 [1,3,10,12,6,5,0,2,7,8] [] [] t226401 = true := by
  dsimp only [t226401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228827_ok,t228828_ok]
  decide +kernel
def t221580 : CertTree := (.advance 8 10 t226403)
theorem t221580_ok : checkTreeNode 11 72 15 [1,3,10,11,7,5,0,2,6,9] [] [] t221580 = true := by
  dsimp only [t221580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226403_ok]
  decide +kernel
def t221579 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221579_ok : checkTreeNode 11 72 15 [1,3,9,0,6,5,14,2,8,7] [] [] t221579 = true := by
  decide +kernel
def t221578 : CertTree := (.advance 8 10 t226402)
theorem t221578_ok : checkTreeNode 11 72 15 [1,3,9,14,6,5,0,2,8,7] [] [] t221578 = true := by
  dsimp only [t221578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226402_ok]
  decide +kernel
def t221577 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t221577_ok : checkTreeNode 11 72 15 [1,3,9,0,6,5,0,2,8,7] [14] [] t221577 = true := by
  decide +kernel
def t221576 : CertTree := (.advance 8 10 t226401)
theorem t221576_ok : checkTreeNode 11 72 15 [1,3,10,12,6,5,0,2,7,8] [] [] t221576 = true := by
  dsimp only [t221576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226401_ok]
  decide +kernel
def t210539 : CertTree := (.advance 0 3 t221580)
theorem t210539_ok : checkTreeNode 11 72 14 [1,3,10,11,7,5,0,2,6,9] [] [] t210539 = true := by
  dsimp only [t210539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221580_ok]
  decide +kernel
def t210538 : CertTree := (.branch false t221577 [(3,t221578),(6,t221579)])
theorem t210538_ok : checkTreeNode 11 72 14 [1,3,9,0,6,5,0,2,8,7] [] [] t210538 = true := by
  dsimp only [t210538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221577_ok,t221578_ok,t221579_ok]
  decide +kernel
def t210537 : CertTree := (.advance 0 3 t221576)
theorem t210537_ok : checkTreeNode 11 72 14 [1,3,10,12,6,5,0,2,7,8] [] [] t210537 = true := by
  dsimp only [t210537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221576_ok]
  decide +kernel
def t189025 : CertTree := (.advance 1 3 t210539)
theorem t189025_ok : checkTreeNode 11 72 13 [1,3,10,11,7,5,0,2,6,9] [] [] t189025 = true := by
  dsimp only [t189025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210539_ok]
  decide +kernel
def t189024 : CertTree := (.advance 0 3 t210538)
theorem t189024_ok : checkTreeNode 11 72 13 [1,3,9,0,6,5,0,2,8,7] [] [] t189024 = true := by
  dsimp only [t189024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210538_ok]
  decide +kernel
def t189023 : CertTree := (.conflictDup 5 7 7 10)
theorem t189023_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,12,2,7,8] [] [] t189023 = true := by
  decide +kernel
def t189022 : CertTree := (.conflictDup 1 3 8 10)
theorem t189022_ok : checkTreeNode 11 72 13 [1,3,12,10,6,5,0,2,7,8] [] [] t189022 = true := by
  decide +kernel
def t189021 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189021_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,0,2,7,8] [12] [] t189021 = true := by
  decide +kernel
def t189020 : CertTree := (.conflictDup 5 7 7 10)
theorem t189020_ok : checkTreeNode 11 72 13 [1,3,10,0,6,5,12,2,7,8] [] [] t189020 = true := by
  decide +kernel
def t189019 : CertTree := (.advance 1 3 t210537)
theorem t189019_ok : checkTreeNode 11 72 13 [1,3,10,12,6,5,0,2,7,8] [] [] t189019 = true := by
  dsimp only [t189019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210537_ok]
  decide +kernel
def t189018 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t189018_ok : checkTreeNode 11 72 13 [1,3,10,0,6,5,0,2,7,8] [12] [] t189018 = true := by
  decide +kernel
def t158745 : CertTree := (.conflictDup 6 8 8 10)
theorem t158745_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,11,2,6,7] [] [] t158745 = true := by
  decide +kernel
def t158744 : CertTree := (.conflictDup 0 3 7 10)
theorem t158744_ok : checkTreeNode 11 72 12 [1,3,11,10,9,5,0,2,6,7] [] [] t158744 = true := by
  decide +kernel
def t158743 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t158743_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,0,2,6,7] [11] [] t158743 = true := by
  decide +kernel
def t158742 : CertTree := (.conflictDup 1 3 6 8)
theorem t158742_ok : checkTreeNode 11 72 12 [1,3,10,0,7,5,11,2,6,9] [] [] t158742 = true := by
  decide +kernel
def t158741 : CertTree := (.advance 4 6 t189025)
theorem t158741_ok : checkTreeNode 11 72 12 [1,3,10,11,7,5,0,2,6,9] [] [] t158741 = true := by
  dsimp only [t158741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189025_ok]
  decide +kernel
def t158740 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t158740_ok : checkTreeNode 11 72 12 [1,3,10,0,7,5,0,2,6,9] [11] [] t158740 = true := by
  decide +kernel
def t158739 : CertTree := (.advance 1 3 t189024)
theorem t158739_ok : checkTreeNode 11 72 12 [1,3,9,0,6,5,0,2,8,7] [] [] t158739 = true := by
  dsimp only [t158739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189024_ok]
  decide +kernel
def t158738 : CertTree := (.branch false t189021 [(2,t189022),(6,t189023)])
theorem t158738_ok : checkTreeNode 11 72 12 [1,3,0,10,6,5,0,2,7,8] [] [] t158738 = true := by
  dsimp only [t158738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189021_ok,t189022_ok,t189023_ok]
  decide +kernel
def t158737 : CertTree := (.branch false t189018 [(3,t189019),(6,t189020)])
theorem t158737_ok : checkTreeNode 11 72 12 [1,3,10,0,6,5,0,2,7,8] [] [] t158737 = true := by
  dsimp only [t158737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189018_ok,t189019_ok,t189020_ok]
  decide +kernel
def t158736 : CertTree := (.conflictDup 4 6 7 9)
theorem t158736_ok : checkTreeNode 11 72 12 [1,3,6,0,8,5,0,2,11,7] [] [] t158736 = true := by
  decide +kernel
def t158735 : CertTree := (.conflictDup 4 6 6 8)
theorem t158735_ok : checkTreeNode 11 72 12 [1,3,6,0,8,5,11,2,0,7] [] [] t158735 = true := by
  decide +kernel
def t158734 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t158734_ok : checkTreeNode 11 72 12 [1,3,6,11,8,5,0,2,0,7] [] [] t158734 = true := by
  decide +kernel
def t158733 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t158733_ok : checkTreeNode 11 72 12 [1,3,6,0,8,5,0,2,0,7] [11] [] t158733 = true := by
  decide +kernel
def t121929 : CertTree := (.conflictDup 5 7 7 10)
theorem t121929_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,10,2,7,6] [] [] t121929 = true := by
  decide +kernel
def t121928 : CertTree := (.conflictDup 4 6 7 10)
theorem t121928_ok : checkTreeNode 11 72 11 [1,3,0,8,10,5,0,2,7,6] [] [] t121928 = true := by
  decide +kernel
def t121927 : CertTree := (.conflictDup 1 3 8 10)
theorem t121927_ok : checkTreeNode 11 72 11 [1,3,10,8,0,5,0,2,7,6] [] [] t121927 = true := by
  decide +kernel
def t121926 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121926_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,0,2,7,6] [10] [] t121926 = true := by
  decide +kernel
def t121925 : CertTree := (.conflictDup 5 7 7 10)
theorem t121925_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,10,2,6,7] [] [] t121925 = true := by
  decide +kernel
def t121924 : CertTree := (.branch false t158743 [(2,t158744),(6,t158745)])
theorem t121924_ok : checkTreeNode 11 72 11 [1,3,0,10,9,5,0,2,6,7] [] [] t121924 = true := by
  dsimp only [t121924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158743_ok,t158744_ok,t158745_ok]
  decide +kernel
def t121923 : CertTree := (.conflictDup 1 3 8 10)
theorem t121923_ok : checkTreeNode 11 72 11 [1,3,10,0,9,5,0,2,6,7] [] [] t121923 = true := by
  decide +kernel
def t121922 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t121922_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,0,2,6,7] [10] [] t121922 = true := by
  decide +kernel
def t121921 : CertTree := (.conflictDup 5 7 7 10)
theorem t121921_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,10,2,6,7] [] [] t121921 = true := by
  decide +kernel
def t121920 : CertTree := (.conflictDup 4 6 7 10)
theorem t121920_ok : checkTreeNode 11 72 11 [1,3,0,9,10,5,0,2,6,7] [] [] t121920 = true := by
  decide +kernel
def t121919 : CertTree := (.conflictDup 1 3 8 10)
theorem t121919_ok : checkTreeNode 11 72 11 [1,3,10,9,0,5,0,2,6,7] [] [] t121919 = true := by
  decide +kernel
def t121918 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121918_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,0,2,6,7] [10] [] t121918 = true := by
  decide +kernel
def t121917 : CertTree := (.conflictDup 5 7 8 10)
theorem t121917_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,10,2,6,9] [] [] t121917 = true := by
  decide +kernel
def t121916 : CertTree := (.conflictDup 3 5 7 10)
theorem t121916_ok : checkTreeNode 11 72 11 [1,3,0,10,7,5,0,2,6,9] [] [] t121916 = true := by
  decide +kernel
def t121915 : CertTree := (.branch false t158740 [(3,t158741),(6,t158742)])
theorem t121915_ok : checkTreeNode 11 72 11 [1,3,10,0,7,5,0,2,6,9] [] [] t121915 = true := by
  dsimp only [t121915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158740_ok,t158741_ok,t158742_ok]
  decide +kernel
def t121914 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t121914_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,0,2,6,9] [10] [] t121914 = true := by
  decide +kernel
def t121913 : CertTree := (.conflictDup 3 5 8 10)
theorem t121913_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,2,6,10] [] [] t121913 = true := by
  decide +kernel
def t121912 : CertTree := (.conflictDup 4 6 6 8)
theorem t121912_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,10,2,6,0] [] [] t121912 = true := by
  decide +kernel
def t121911 : CertTree := (.dual 10000 [(909,p 0xa94a48a520a94730839439c8),(5455,p 0x5294)] [])
theorem t121911_ok : checkTreeNode 11 72 11 [1,3,10,9,7,5,0,2,6,0] [] [] t121911 = true := by
  decide +kernel
def t121910 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121910_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,2,6,0] [10] [] t121910 = true := by
  decide +kernel
def t121909 : CertTree := (.conflictDup 5 7 8 10)
theorem t121909_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,10,2,6,9] [] [] t121909 = true := by
  decide +kernel
def t121908 : CertTree := (.conflictDup 4 6 8 10)
theorem t121908_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,0,2,6,9] [] [] t121908 = true := by
  decide +kernel
def t121907 : CertTree := (.conflictDup 2 4 7 10)
theorem t121907_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,0,2,6,9] [] [] t121907 = true := by
  decide +kernel
def t121906 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121906_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,2,6,9] [10] [] t121906 = true := by
  decide +kernel
def t121905 : CertTree := (.conflictDup 3 5 8 10)
theorem t121905_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,2,6,10] [] [] t121905 = true := by
  decide +kernel
def t121904 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t121904_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,10,2,6,0] [] [] t121904 = true := by
  decide +kernel
def t121903 : CertTree := (.conflictDup 0 3 4 6)
theorem t121903_ok : checkTreeNode 11 72 11 [1,3,10,7,9,5,0,2,6,0] [] [] t121903 = true := by
  decide +kernel
def t121902 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t121902_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,2,6,0] [10] [] t121902 = true := by
  decide +kernel
def t121901 : CertTree := (.advance 4 6 t158739)
theorem t121901_ok : checkTreeNode 11 72 11 [1,3,9,0,6,5,0,2,8,7] [] [] t121901 = true := by
  dsimp only [t121901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158739_ok]
  decide +kernel
def t121900 : CertTree := (.conflictDup 5 7 8 10)
theorem t121900_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,10,2,7,8] [] [] t121900 = true := by
  decide +kernel
def t121899 : CertTree := (.advance 4 6 t158738)
theorem t121899_ok : checkTreeNode 11 72 11 [1,3,0,10,6,5,0,2,7,8] [] [] t121899 = true := by
  dsimp only [t121899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158738_ok]
  decide +kernel
def t121898 : CertTree := (.advance 4 6 t158737)
theorem t121898_ok : checkTreeNode 11 72 11 [1,3,10,0,6,5,0,2,7,8] [] [] t121898 = true := by
  dsimp only [t121898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158737_ok]
  decide +kernel
def t121897 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t121897_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,0,2,7,8] [10] [] t121897 = true := by
  decide +kernel
def t121896 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t121896_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,10,2,9,7] [] [] t121896 = true := by
  decide +kernel
def t121895 : CertTree := (.conflictDup 2 4 8 10)
theorem t121895_ok : checkTreeNode 11 72 11 [1,3,10,6,8,5,0,2,9,7] [] [] t121895 = true := by
  decide +kernel
def t121894 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t121894_ok : checkTreeNode 11 72 11 [1,3,0,6,8,5,0,2,9,7] [10] [] t121894 = true := by
  decide +kernel
def t121893 : CertTree := (.conflictDup 5 7 8 10)
theorem t121893_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,10,2,7,8] [] [] t121893 = true := by
  decide +kernel
def t121892 : CertTree := (.conflictDup 4 6 8 10)
theorem t121892_ok : checkTreeNode 11 72 11 [1,3,0,6,10,5,0,2,7,8] [] [] t121892 = true := by
  decide +kernel
def t121891 : CertTree := (.dual 4 [(1,p 0x1120e61a3148)] [])
theorem t121891_ok : checkTreeNode 11 72 11 [1,3,10,6,0,5,0,2,7,8] [] [] t121891 = true := by
  decide +kernel
def t121890 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121890_ok : checkTreeNode 11 72 11 [1,3,0,6,0,5,0,2,7,8] [10] [] t121890 = true := by
  decide +kernel
def t121889 : CertTree := (.conflictDup 5 8 8 10)
theorem t121889_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,10,2,9,8] [] [] t121889 = true := by
  decide +kernel
def t121888 : CertTree := (.conflictDup 1 4 7 10)
theorem t121888_ok : checkTreeNode 11 72 11 [1,3,10,6,7,5,0,2,9,8] [] [] t121888 = true := by
  decide +kernel
def t121887 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t121887_ok : checkTreeNode 11 72 11 [1,3,0,6,7,5,0,2,9,8] [10] [] t121887 = true := by
  decide +kernel
def t121886 : CertTree := (.branch false t158733 [(3,t158734),(6,t158735),(8,t158736)])
theorem t121886_ok : checkTreeNode 11 72 11 [1,3,6,0,8,5,0,2,0,7] [] [] t121886 = true := by
  dsimp only [t121886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158733_ok,t158734_ok,t158735_ok,t158736_ok]
  decide +kernel
def t83280 : CertTree := (.branch false t121926 [(2,t121927),(4,t121928),(6,t121929)])
theorem t83280_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,0,2,7,6] [] [] t83280 = true := by
  dsimp only [t83280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121926_ok,t121927_ok,t121928_ok,t121929_ok]
  decide +kernel
def t83279 : CertTree := (.conflictDup 5 7 8 10)
theorem t83279_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,9,2,8,6] [] [] t83279 = true := by
  decide +kernel
def t83278 : CertTree := (.conflictDup 3 5 7 10)
theorem t83278_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,0,2,8,6] [] [] t83278 = true := by
  decide +kernel
def t83277 : CertTree := (.conflictDup 1 3 4 6)
theorem t83277_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,0,2,8,6] [] [] t83277 = true := by
  decide +kernel
def t83276 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83276_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,2,8,6] [9] [] t83276 = true := by
  decide +kernel
def t83275 : CertTree := (.conflictDup 5 8 8 10)
theorem t83275_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,8,2,9,6] [] [] t83275 = true := by
  decide +kernel
def t83274 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83274_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,8,2,0,6] [] [] t83274 = true := by
  decide +kernel
def t83273 : CertTree := (.conflictDup 0 3 5 7)
theorem t83273_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,8,2,0,6] [] [] t83273 = true := by
  decide +kernel
def t83272 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t83272_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,8,2,0,6] [9] [] t83272 = true := by
  decide +kernel
def t83271 : CertTree := (.conflictDup 3 5 8 10)
theorem t83271_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,0,2,9,6] [] [] t83271 = true := by
  decide +kernel
def t83270 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83270_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,9,2,0,6] [] [] t83270 = true := by
  decide +kernel
def t83269 : CertTree := (.conflictDup 1 3 4 6)
theorem t83269_ok : checkTreeNode 11 72 10 [1,3,9,8,7,5,0,2,0,6] [] [] t83269 = true := by
  decide +kernel
def t83268 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83268_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,0,2,0,6] [9] [] t83268 = true := by
  decide +kernel
def t83267 : CertTree := (.conflictDup 5 7 8 10)
theorem t83267_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,9,2,8,6] [] [] t83267 = true := by
  decide +kernel
def t83266 : CertTree := (.conflictDup 4 6 8 10)
theorem t83266_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,0,2,8,6] [] [] t83266 = true := by
  decide +kernel
def t83265 : CertTree := (.conflictDup 2 4 7 10)
theorem t83265_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,0,2,8,6] [] [] t83265 = true := by
  decide +kernel
def t83264 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83264_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,2,8,6] [9] [] t83264 = true := by
  decide +kernel
def t83263 : CertTree := (.conflictDup 5 8 8 10)
theorem t83263_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,8,2,9,6] [] [] t83263 = true := by
  decide +kernel
def t83262 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83262_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,8,2,0,6] [] [] t83262 = true := by
  decide +kernel
def t83261 : CertTree := (.conflictDup 0 3 5 7)
theorem t83261_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,8,2,0,6] [] [] t83261 = true := by
  decide +kernel
def t83260 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83260_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,8,2,0,6] [9] [] t83260 = true := by
  decide +kernel
def t83259 : CertTree := (.conflictDup 3 5 8 10)
theorem t83259_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,0,2,9,6] [] [] t83259 = true := by
  decide +kernel
def t83258 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t83258_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,9,2,0,6] [] [] t83258 = true := by
  decide +kernel
def t83257 : CertTree := (.conflictDup 0 3 4 6)
theorem t83257_ok : checkTreeNode 11 72 10 [1,3,9,7,8,5,0,2,0,6] [] [] t83257 = true := by
  decide +kernel
def t83256 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83256_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,0,2,0,6] [9] [] t83256 = true := by
  decide +kernel
def t83255 : CertTree := (.conflictDup 0 3 7 9)
theorem t83255_ok : checkTreeNode 11 72 10 [1,3,7,0,8,5,0,2,9,6] [] [] t83255 = true := by
  decide +kernel
def t83254 : CertTree := (.conflictDup 0 3 6 8)
theorem t83254_ok : checkTreeNode 11 72 10 [1,3,7,0,8,5,9,2,0,6] [] [] t83254 = true := by
  decide +kernel
def t83253 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83253_ok : checkTreeNode 11 72 10 [1,3,7,9,8,5,0,2,0,6] [] [] t83253 = true := by
  decide +kernel
def t83252 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83252_ok : checkTreeNode 11 72 10 [1,3,7,0,8,5,0,2,0,6] [9] [] t83252 = true := by
  decide +kernel
def t83251 : CertTree := (.dual 5 [(1,p 0x3c924318818c2),(1,p 0x59218c6),(1,p 0x162108),(1,p 0x2108)] [])
theorem t83251_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,9,2,6,7] [] [] t83251 = true := by
  decide +kernel
def t83250 : CertTree := (.branch false t121922 [(2,t121923),(3,t121924),(6,t121925)])
theorem t83250_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,0,2,6,7] [] [] t83250 = true := by
  dsimp only [t83250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121922_ok,t121923_ok,t121924_ok,t121925_ok]
  decide +kernel
def t83249 : CertTree := (.branch false t121918 [(2,t121919),(4,t121920),(6,t121921)])
theorem t83249_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,0,2,6,7] [] [] t83249 = true := by
  dsimp only [t83249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121918_ok,t121919_ok,t121920_ok,t121921_ok]
  decide +kernel
def t83248 : CertTree := (.conflictDup 0 3 8 10)
theorem t83248_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,0,2,6,7] [] [] t83248 = true := by
  decide +kernel
def t83247 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t83247_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,0,2,6,7] [9] [] t83247 = true := by
  decide +kernel
def t83246 : CertTree := (.branch false t121914 [(2,t121915),(3,t121916),(6,t121917)])
theorem t83246_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,2,6,9] [] [] t83246 = true := by
  dsimp only [t83246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121914_ok,t121915_ok,t121916_ok,t121917_ok]
  decide +kernel
def t83245 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83245_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,9,2,6,0] [] [] t83245 = true := by
  decide +kernel
def t83244 : CertTree := (.branch false t121910 [(2,t121911),(6,t121912),(9,t121913)])
theorem t83244_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,0,2,6,0] [] [] t83244 = true := by
  dsimp only [t83244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121910_ok,t121911_ok,t121912_ok,t121913_ok]
  decide +kernel
def t83243 : CertTree := (.conflictDup 1 3 4 6)
theorem t83243_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,0,2,6,0] [] [] t83243 = true := by
  decide +kernel
def t83242 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83242_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,2,6,0] [9] [] t83242 = true := by
  decide +kernel
def t83241 : CertTree := (.branch false t121906 [(2,t121907),(4,t121908),(6,t121909)])
theorem t83241_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,2,6,9] [] [] t83241 = true := by
  dsimp only [t83241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121906_ok,t121907_ok,t121908_ok,t121909_ok]
  decide +kernel
def t83240 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83240_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,9,2,6,0] [] [] t83240 = true := by
  decide +kernel
def t83239 : CertTree := (.branch false t121902 [(2,t121903),(6,t121904),(9,t121905)])
theorem t83239_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,0,2,6,0] [] [] t83239 = true := by
  dsimp only [t83239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121902_ok,t121903_ok,t121904_ok,t121905_ok]
  decide +kernel
def t83238 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83238_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,0,2,6,0] [] [] t83238 = true := by
  decide +kernel
def t83237 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83237_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,2,6,0] [9] [] t83237 = true := by
  decide +kernel
def t83236 : CertTree := (.conflictDup 4 6 6 8)
theorem t83236_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,9,2,8,7] [] [] t83236 = true := by
  decide +kernel
def t83235 : CertTree := (.conflictDup 3 5 8 10)
theorem t83235_ok : checkTreeNode 11 72 10 [1,3,0,9,6,5,0,2,8,7] [] [] t83235 = true := by
  decide +kernel
def t83234 : CertTree := (.advance 7 9 t121901)
theorem t83234_ok : checkTreeNode 11 72 10 [1,3,9,0,6,5,0,2,8,7] [] [] t83234 = true := by
  dsimp only [t83234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121901_ok]
  decide +kernel
def t83233 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83233_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,2,8,7] [9] [] t83233 = true := by
  decide +kernel
def t83232 : CertTree := (.conflictDup 4 6 7 9)
theorem t83232_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,0,2,9,7] [] [] t83232 = true := by
  decide +kernel
def t83231 : CertTree := (.conflictDup 4 6 6 8)
theorem t83231_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,9,2,0,7] [] [] t83231 = true := by
  decide +kernel
def t83230 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83230_ok : checkTreeNode 11 72 10 [1,3,9,8,6,5,0,2,0,7] [] [] t83230 = true := by
  decide +kernel
def t83229 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83229_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,0,2,0,7] [9] [] t83229 = true := by
  decide +kernel
def t83228 : CertTree := (.branch false t121897 [(2,t121898),(3,t121899),(6,t121900)])
theorem t83228_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,2,7,8] [] [] t83228 = true := by
  dsimp only [t83228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121897_ok,t121898_ok,t121899_ok,t121900_ok]
  decide +kernel
def t83227 : CertTree := (.conflictDup 4 6 7 9)
theorem t83227_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,2,9,8] [] [] t83227 = true := by
  decide +kernel
def t83226 : CertTree := (.conflictDup 4 6 6 8)
theorem t83226_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,9,2,0,8] [] [] t83226 = true := by
  decide +kernel
def t83225 : CertTree := (.conflictDup 0 3 3 5)
theorem t83225_ok : checkTreeNode 11 72 10 [1,3,9,7,6,5,0,2,0,8] [] [] t83225 = true := by
  decide +kernel
def t83224 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83224_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,2,0,8] [9] [] t83224 = true := by
  decide +kernel
def t83223 : CertTree := (.dual 10001 [(526,p 0x2239482c418820c2),(527,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t83223_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,9,2,8,7] [] [] t83223 = true := by
  decide +kernel
def t83222 : CertTree := (.conflictDup 3 5 8 10)
theorem t83222_ok : checkTreeNode 11 72 10 [1,3,0,6,9,5,0,2,8,7] [] [] t83222 = true := by
  decide +kernel
def t83221 : CertTree := (.conflictDup 2 4 8 10)
theorem t83221_ok : checkTreeNode 11 72 10 [1,3,9,6,0,5,0,2,8,7] [] [] t83221 = true := by
  decide +kernel
def t83220 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83220_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,2,8,7] [9] [] t83220 = true := by
  decide +kernel
def t83219 : CertTree := (.branch false t121894 [(2,t121895),(6,t121896)])
theorem t83219_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,0,2,9,7] [] [] t83219 = true := by
  dsimp only [t83219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121894_ok,t121895_ok,t121896_ok]
  decide +kernel
def t83218 : CertTree := (.conflictDup 3 5 5 7)
theorem t83218_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,9,2,0,7] [] [] t83218 = true := by
  decide +kernel
def t83217 : CertTree := (.conflictDup 0 3 4 6)
theorem t83217_ok : checkTreeNode 11 72 10 [1,3,9,6,8,5,0,2,0,7] [] [] t83217 = true := by
  decide +kernel
def t83216 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83216_ok : checkTreeNode 11 72 10 [1,3,0,6,8,5,0,2,0,7] [9] [] t83216 = true := by
  decide +kernel
def t83215 : CertTree := (.branch false t121890 [(2,t121891),(4,t121892),(6,t121893)])
theorem t83215_ok : checkTreeNode 11 72 10 [1,3,0,6,0,5,0,2,7,8] [] [] t83215 = true := by
  dsimp only [t83215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121890_ok,t121891_ok,t121892_ok,t121893_ok]
  decide +kernel
def t83214 : CertTree := (.branch false t121887 [(2,t121888),(6,t121889)])
theorem t83214_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,2,9,8] [] [] t83214 = true := by
  dsimp only [t83214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121887_ok,t121888_ok,t121889_ok]
  decide +kernel
def t83213 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t83213_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,9,2,0,8] [] [] t83213 = true := by
  decide +kernel
def t83212 : CertTree := (.conflictDup 1 3 4 6)
theorem t83212_ok : checkTreeNode 11 72 10 [1,3,9,6,7,5,0,2,0,8] [] [] t83212 = true := by
  decide +kernel
def t83211 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83211_ok : checkTreeNode 11 72 10 [1,3,0,6,7,5,0,2,0,8] [9] [] t83211 = true := by
  decide +kernel
def t83210 : CertTree := (.advance 0 3 t121886)
theorem t83210_ok : checkTreeNode 11 72 10 [1,3,6,0,8,5,0,2,0,7] [] [] t83210 = true := by
  dsimp only [t83210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121886_ok]
  decide +kernel
def t49205 : CertTree := (.conflictDup 5 7 8 10)
theorem t49205_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,8,2,7,6] [] [] t49205 = true := by
  decide +kernel
def t49204 : CertTree := (.conflictDup 4 6 8 10)
theorem t49204_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,0,2,7,6] [] [] t49204 = true := by
  decide +kernel
def t49203 : CertTree := (.advance 7 9 t83280)
theorem t49203_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,0,2,7,6] [] [] t49203 = true := by
  dsimp only [t49203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83280_ok]
  decide +kernel
def t49202 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t49202_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,0,2,7,6] [] [] t49202 = true := by
  decide +kernel
def t49201 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t49201_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,0,2,7,6] [8] [] t49201 = true := by
  decide +kernel
def t49200 : CertTree := (.branch false t83276 [(2,t83277),(3,t83278),(6,t83279)])
theorem t49200_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,2,8,6] [] [] t49200 = true := by
  dsimp only [t49200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83276_ok,t83277_ok,t83278_ok,t83279_ok]
  decide +kernel
def t49199 : CertTree := (.branch false t83272 [(2,t83273),(3,t83274),(8,t83275)])
theorem t49199_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,8,2,0,6] [] [] t49199 = true := by
  dsimp only [t49199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83272_ok,t83273_ok,t83274_ok,t83275_ok]
  decide +kernel
def t49198 : CertTree := (.branch false t83268 [(2,t83269),(6,t83270),(8,t83271)])
theorem t49198_ok : checkTreeNode 11 72 9 [1,3,0,8,7,5,0,2,0,6] [] [] t49198 = true := by
  dsimp only [t49198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83268_ok,t83269_ok,t83270_ok,t83271_ok]
  decide +kernel
def t49197 : CertTree := (.conflictDup 0 3 4 6)
theorem t49197_ok : checkTreeNode 11 72 9 [1,3,8,0,7,5,0,2,0,6] [] [] t49197 = true := by
  decide +kernel
def t49196 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49196_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,2,0,6] [8] [] t49196 = true := by
  decide +kernel
def t49195 : CertTree := (.branch false t83264 [(2,t83265),(4,t83266),(6,t83267)])
theorem t49195_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,2,8,6] [] [] t49195 = true := by
  dsimp only [t49195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83264_ok,t83265_ok,t83266_ok,t83267_ok]
  decide +kernel
def t49194 : CertTree := (.branch false t83260 [(2,t83261),(4,t83262),(8,t83263)])
theorem t49194_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,8,2,0,6] [] [] t49194 = true := by
  dsimp only [t49194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83260_ok,t83261_ok,t83262_ok,t83263_ok]
  decide +kernel
def t49193 : CertTree := (.branch false t83256 [(2,t83257),(6,t83258),(8,t83259)])
theorem t49193_ok : checkTreeNode 11 72 9 [1,3,0,7,8,5,0,2,0,6] [] [] t49193 = true := by
  dsimp only [t49193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83256_ok,t83257_ok,t83258_ok,t83259_ok]
  decide +kernel
def t49192 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t49192_ok : checkTreeNode 11 72 9 [1,3,8,7,0,5,0,2,0,6] [] [] t49192 = true := by
  decide +kernel
def t49191 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49191_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,2,0,6] [8] [] t49191 = true := by
  decide +kernel
def t49190 : CertTree := (.conflictDup 1 3 7 9)
theorem t49190_ok : checkTreeNode 11 72 9 [1,3,7,0,0,5,0,2,8,6] [] [] t49190 = true := by
  decide +kernel
def t49189 : CertTree := (.conflictDup 1 3 6 8)
theorem t49189_ok : checkTreeNode 11 72 9 [1,3,7,0,0,5,8,2,0,6] [] [] t49189 = true := by
  decide +kernel
def t49188 : CertTree := (.branch false t83252 [(3,t83253),(6,t83254),(8,t83255)])
theorem t49188_ok : checkTreeNode 11 72 9 [1,3,7,0,8,5,0,2,0,6] [] [] t49188 = true := by
  dsimp only [t49188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83252_ok,t83253_ok,t83254_ok,t83255_ok]
  decide +kernel
def t49187 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t49187_ok : checkTreeNode 11 72 9 [1,3,7,8,0,5,0,2,0,6] [] [] t49187 = true := by
  decide +kernel
def t49186 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49186_ok : checkTreeNode 11 72 9 [1,3,7,0,0,5,0,2,0,6] [8] [] t49186 = true := by
  decide +kernel
def t49185 : CertTree := (.branch false t83247 [(2,t83248),(3,t83249),(4,t83250),(6,t83251)])
theorem t49185_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,0,2,6,7] [] [] t49185 = true := by
  dsimp only [t49185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83247_ok,t83248_ok,t83249_ok,t83250_ok,t83251_ok]
  decide +kernel
def t49184 : CertTree := (.branch false t83242 [(2,t83243),(3,t83244),(6,t83245),(9,t83246)])
theorem t49184_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,2,6,0] [] [] t49184 = true := by
  dsimp only [t49184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83242_ok,t83243_ok,t83244_ok,t83245_ok,t83246_ok]
  decide +kernel
def t49183 : CertTree := (.branch false t83237 [(2,t83238),(4,t83239),(6,t83240),(9,t83241)])
theorem t49183_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,2,6,0] [] [] t49183 = true := by
  dsimp only [t49183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83237_ok,t83238_ok,t83239_ok,t83240_ok,t83241_ok]
  decide +kernel
def t49182 : CertTree := (.branch false t83233 [(2,t83234),(3,t83235),(6,t83236)])
theorem t49182_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,2,8,7] [] [] t49182 = true := by
  dsimp only [t49182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83233_ok,t83234_ok,t83235_ok,t83236_ok]
  decide +kernel
def t49181 : CertTree := (.dual 9999 [(690,p 0x2a5250292712930f2c418820c2),(689,p 0x2a5250292712930d24418820c2),(345,p 0x1294891c318818c2)] [])
theorem t49181_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,8,2,0,7] [] [] t49181 = true := by
  decide +kernel
def t49180 : CertTree := (.branch false t83229 [(2,t83230),(6,t83231),(8,t83232)])
theorem t49180_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,0,2,0,7] [] [] t49180 = true := by
  dsimp only [t49180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83229_ok,t83230_ok,t83231_ok,t83232_ok]
  decide +kernel
def t49179 : CertTree := (.conflictDup 1 3 4 6)
theorem t49179_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,0,2,0,7] [] [] t49179 = true := by
  decide +kernel
def t49178 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49178_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,2,0,7] [8] [] t49178 = true := by
  decide +kernel
def t49177 : CertTree := (.advance 7 9 t83228)
theorem t49177_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,2,7,8] [] [] t49177 = true := by
  dsimp only [t49177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83228_ok]
  decide +kernel
def t49176 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t49176_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,8,2,7,0] [] [] t49176 = true := by
  decide +kernel
def t49175 : CertTree := (.dual 10003 [(556,p 0xa94a48a520a94730939441c834618830c2),(555,p 0x2a529229482641cc24418820c2),(5556,p 0x5294)] [])
theorem t49175_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,0,2,7,0] [] [] t49175 = true := by
  decide +kernel
def t49174 : CertTree := (.conflictDup 1 3 4 6)
theorem t49174_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,0,2,7,0] [] [] t49174 = true := by
  decide +kernel
def t49173 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t49173_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,2,7,0] [8] [] t49173 = true := by
  decide +kernel
def t49172 : CertTree := (.branch false t83224 [(2,t83225),(6,t83226),(8,t83227)])
theorem t49172_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,2,0,8] [] [] t49172 = true := by
  dsimp only [t49172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83224_ok,t83225_ok,t83226_ok,t83227_ok]
  decide +kernel
def t49171 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t49171_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,2,8,0] [] [] t49171 = true := by
  decide +kernel
def t49170 : CertTree := (.conflictDup 3 5 5 7)
theorem t49170_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,8,2,0,0] [] [] t49170 = true := by
  decide +kernel
def t49169 : CertTree := (.conflictDup 1 3 4 6)
theorem t49169_ok : checkTreeNode 11 72 9 [1,3,8,7,6,5,0,2,0,0] [] [] t49169 = true := by
  decide +kernel
def t49168 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t49168_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,2,0,0] [8] [] t49168 = true := by
  decide +kernel
def t49167 : CertTree := (.branch false t83220 [(2,t83221),(4,t83222),(6,t83223)])
theorem t49167_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,2,8,7] [] [] t49167 = true := by
  dsimp only [t49167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83220_ok,t83221_ok,t83222_ok,t83223_ok]
  decide +kernel
def t49166 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622314824418820c2),(526,p 0x2a525025271e314824418820c2)] [])
theorem t49166_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,8,2,0,7] [] [] t49166 = true := by
  decide +kernel
def t49165 : CertTree := (.branch false t83216 [(2,t83217),(6,t83218),(8,t83219)])
theorem t49165_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,0,2,0,7] [] [] t49165 = true := by
  dsimp only [t49165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83216_ok,t83217_ok,t83218_ok,t83219_ok]
  decide +kernel
def t49164 : CertTree := (.dual 10001 [(909,p 0xa94941120e61e3148),(1364,p 0xa94941120e61a2948),(454,p 0xa4a4314a)] [])
theorem t49164_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,0,2,0,7] [] [] t49164 = true := by
  decide +kernel
def t49163 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49163_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,2,0,7] [8] [] t49163 = true := by
  decide +kernel
def t49162 : CertTree := (.advance 7 9 t83215)
theorem t49162_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,2,7,8] [] [] t49162 = true := by
  dsimp only [t49162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83215_ok]
  decide +kernel
def t49161 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t49161_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,8,2,7,0] [] [] t49161 = true := by
  decide +kernel
def t49160 : CertTree := (.dual 10003 [(556,p 0xa94a48a520a94730939441c834618830c2),(555,p 0x2a529229482641cc24418820c2),(5556,p 0x5294)] [])
theorem t49160_ok : checkTreeNode 11 72 9 [1,3,0,6,8,5,0,2,7,0] [] [] t49160 = true := by
  decide +kernel
def t49159 : CertTree := (.dual 9999 [(833,p 0x15294914a41324e61a2948),(2500,p 0x15294914a40f1ce61a2948)] [])
theorem t49159_ok : checkTreeNode 11 72 9 [1,3,8,6,0,5,0,2,7,0] [] [] t49159 = true := by
  decide +kernel
def t49158 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49158_ok : checkTreeNode 11 72 9 [1,3,0,6,0,5,0,2,7,0] [8] [] t49158 = true := by
  decide +kernel
def t49157 : CertTree := (.branch false t83211 [(2,t83212),(6,t83213),(8,t83214)])
theorem t49157_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,2,0,8] [] [] t49157 = true := by
  dsimp only [t49157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83211_ok,t83212_ok,t83213_ok,t83214_ok]
  decide +kernel
def t49156 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t49156_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,2,8,0] [] [] t49156 = true := by
  decide +kernel
def t49155 : CertTree := (.conflictDup 3 5 5 7)
theorem t49155_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,8,2,0,0] [] [] t49155 = true := by
  decide +kernel
def t49154 : CertTree := (.conflictDup 0 3 4 6)
theorem t49154_ok : checkTreeNode 11 72 9 [1,3,8,6,7,5,0,2,0,0] [] [] t49154 = true := by
  decide +kernel
def t49153 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t49153_ok : checkTreeNode 11 72 9 [1,3,0,6,7,5,0,2,0,0] [8] [] t49153 = true := by
  decide +kernel
def t49152 : CertTree := (.conflictDup 0 3 7 9)
theorem t49152_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,0,2,8,7] [] [] t49152 = true := by
  decide +kernel
def t49151 : CertTree := (.conflictDup 0 3 6 8)
theorem t49151_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,8,2,0,7] [] [] t49151 = true := by
  decide +kernel
def t49150 : CertTree := (.advance 1 3 t83210)
theorem t49150_ok : checkTreeNode 11 72 9 [1,3,6,0,8,5,0,2,0,7] [] [] t49150 = true := by
  dsimp only [t49150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83210_ok]
  decide +kernel
def t49149 : CertTree := (.dual 10001 [(909,p 0xa94941120e61e3148),(1364,p 0xa94941120e61a2948),(454,p 0xa4a4314a)] [])
theorem t49149_ok : checkTreeNode 11 72 9 [1,3,6,8,0,5,0,2,0,7] [] [] t49149 = true := by
  decide +kernel
def t49148 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49148_ok : checkTreeNode 11 72 9 [1,3,6,0,0,5,0,2,0,7] [8] [] t49148 = true := by
  decide +kernel
def t24950 : CertTree := (.branch false t49201 [(2,t49202),(3,t49203),(4,t49204),(6,t49205)])
theorem t24950_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,2,7,6] [] [] t24950 = true := by
  dsimp only [t24950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49201_ok,t49202_ok,t49203_ok,t49204_ok,t49205_ok]
  decide +kernel
def t24949 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c44d24418820c2)] [])
theorem t24949_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,7,2,0,6] [] [] t24949 = true := by
  decide +kernel
def t24948 : CertTree := (.branch false t49196 [(2,t49197),(3,t49198),(6,t49199),(8,t49200)])
theorem t24948_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,0,2,0,6] [] [] t24948 = true := by
  dsimp only [t24948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49196_ok,t49197_ok,t49198_ok,t49199_ok,t49200_ok]
  decide +kernel
def t24947 : CertTree := (.branch false t49191 [(2,t49192),(4,t49193),(6,t49194),(8,t49195)])
theorem t24947_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,0,2,0,6] [] [] t24947 = true := by
  dsimp only [t24947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49191_ok,t49192_ok,t49193_ok,t49194_ok,t49195_ok]
  decide +kernel
def t24946 : CertTree := (.branch false t49186 [(3,t49187),(4,t49188),(6,t49189),(8,t49190)])
theorem t24946_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,0,2,0,6] [] [] t24946 = true := by
  dsimp only [t24946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49186_ok,t49187_ok,t49188_ok,t49189_ok,t49190_ok]
  decide +kernel
def t24945 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t24945_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,2,0,6] [7] [] t24945 = true := by
  decide +kernel
def t24944 : CertTree := (.advance 7 9 t49185)
theorem t24944_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,2,6,7] [] [] t24944 = true := by
  dsimp only [t24944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49185_ok]
  decide +kernel
def t24943 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t24943_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,7,2,6,0] [] [] t24943 = true := by
  decide +kernel
def t24942 : CertTree := (.advance 7 9 t49184)
theorem t24942_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,0,2,6,0] [] [] t24942 = true := by
  dsimp only [t24942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49184_ok]
  decide +kernel
def t24941 : CertTree := (.advance 7 9 t49183)
theorem t24941_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,0,2,6,0] [] [] t24941 = true := by
  dsimp only [t24941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49183_ok]
  decide +kernel
def t24940 : CertTree := (.dual 10000 [(1111,p 0x15294914a41320e61a58841842082102),(2222,p 0x2a529220e71a2108),(2223,p 0x294a162108)] [])
theorem t24940_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,0,2,6,0] [] [] t24940 = true := by
  decide +kernel
def t24939 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t24939_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,2,6,0] [7] [] t24939 = true := by
  decide +kernel
def t24938 : CertTree := (.branch false t49178 [(2,t49179),(3,t49180),(6,t49181),(8,t49182)])
theorem t24938_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,2,0,7] [] [] t24938 = true := by
  dsimp only [t24938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49178_ok,t49179_ok,t49180_ok,t49181_ok,t49182_ok]
  decide +kernel
def t24937 : CertTree := (.branch false t49173 [(2,t49174),(3,t49175),(6,t49176),(9,t49177)])
theorem t24937_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,2,7,0] [] [] t24937 = true := by
  dsimp only [t24937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49173_ok,t49174_ok,t49175_ok,t49176_ok,t49177_ok]
  decide +kernel
def t24936 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t24936_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,7,2,0,0] [] [] t24936 = true := by
  decide +kernel
def t24935 : CertTree := (.branch false t49168 [(2,t49169),(6,t49170),(8,t49171),(9,t49172)])
theorem t24935_ok : checkTreeNode 11 72 8 [1,3,0,7,6,5,0,2,0,0] [] [] t24935 = true := by
  dsimp only [t24935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49168_ok,t49169_ok,t49170_ok,t49171_ok,t49172_ok]
  decide +kernel
def t24934 : CertTree := (.conflictDup 0 3 4 6)
theorem t24934_ok : checkTreeNode 11 72 8 [1,3,7,0,6,5,0,2,0,0] [] [] t24934 = true := by
  decide +kernel
def t24933 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t24933_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,2,0,0] [7] [] t24933 = true := by
  decide +kernel
def t24932 : CertTree := (.branch false t49163 [(2,t49164),(4,t49165),(6,t49166),(8,t49167)])
theorem t24932_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,2,0,7] [] [] t24932 = true := by
  dsimp only [t24932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49163_ok,t49164_ok,t49165_ok,t49166_ok,t49167_ok]
  decide +kernel
def t24931 : CertTree := (.branch false t49158 [(2,t49159),(4,t49160),(6,t49161),(9,t49162)])
theorem t24931_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,2,7,0] [] [] t24931 = true := by
  dsimp only [t24931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49158_ok,t49159_ok,t49160_ok,t49161_ok,t49162_ok]
  decide +kernel
def t24930 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t24930_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,7,2,0,0] [] [] t24930 = true := by
  decide +kernel
def t24929 : CertTree := (.branch false t49153 [(2,t49154),(6,t49155),(8,t49156),(9,t49157)])
theorem t24929_ok : checkTreeNode 11 72 8 [1,3,0,6,7,5,0,2,0,0] [] [] t24929 = true := by
  dsimp only [t24929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49153_ok,t49154_ok,t49155_ok,t49156_ok,t49157_ok]
  decide +kernel
def t24928 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t24928_ok : checkTreeNode 11 72 8 [1,3,7,6,0,5,0,2,0,0] [] [] t24928 = true := by
  decide +kernel
def t24927 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t24927_ok : checkTreeNode 11 72 8 [1,3,0,6,0,5,0,2,0,0] [7] [] t24927 = true := by
  decide +kernel
def t24926 : CertTree := (.branch false t49148 [(3,t49149),(4,t49150),(6,t49151),(8,t49152)])
theorem t24926_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,0,2,0,7] [] [] t24926 = true := by
  dsimp only [t24926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49148_ok,t49149_ok,t49150_ok,t49151_ok,t49152_ok]
  decide +kernel
def t24925 : CertTree := (.conflictDup 1 3 7 9)
theorem t24925_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,0,2,7,0] [] [] t24925 = true := by
  decide +kernel
def t24924 : CertTree := (.conflictDup 1 3 6 8)
theorem t24924_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,7,2,0,0] [] [] t24924 = true := by
  decide +kernel
def t24923 : CertTree := (.dual 10003 [(667,p 0x1554a4a0990730839468c41852082902),(2666,p 0x2a992940839c2108),(667,p 0x154c94a02108)] [])
theorem t24923_ok : checkTreeNode 11 72 8 [1,3,6,0,7,5,0,2,0,0] [] [] t24923 = true := by
  decide +kernel
def t24922 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t24922_ok : checkTreeNode 11 72 8 [1,3,6,7,0,5,0,2,0,0] [] [] t24922 = true := by
  decide +kernel
def t24921 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t24921_ok : checkTreeNode 11 72 8 [1,3,6,0,0,5,0,2,0,0] [7] [] t24921 = true := by
  decide +kernel
def t10038 : CertTree := (.branch false t24945 [(2,t24946),(3,t24947),(4,t24948),(6,t24949),(8,t24950)])
theorem t10038_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,2,0,6] [] [] t10038 = true := by
  dsimp only [t10038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24945_ok,t24946_ok,t24947_ok,t24948_ok,t24949_ok,t24950_ok]
  decide +kernel
def t10037 : CertTree := (.branch false t24939 [(2,t24940),(3,t24941),(4,t24942),(6,t24943),(9,t24944)])
theorem t10037_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,2,6,0] [] [] t10037 = true := by
  dsimp only [t10037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24939_ok,t24940_ok,t24941_ok,t24942_ok,t24943_ok,t24944_ok]
  decide +kernel
def t10036 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t10036_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,6,2,0,0] [] [] t10036 = true := by
  decide +kernel
def t10035 : CertTree := (.branch false t24933 [(2,t24934),(3,t24935),(6,t24936),(8,t24937),(9,t24938)])
theorem t10035_ok : checkTreeNode 11 72 7 [1,3,0,0,6,5,0,2,0,0] [] [] t10035 = true := by
  dsimp only [t10035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24933_ok,t24934_ok,t24935_ok,t24936_ok,t24937_ok,t24938_ok]
  decide +kernel
def t10034 : CertTree := (.branch false t24927 [(2,t24928),(4,t24929),(6,t24930),(8,t24931),(9,t24932)])
theorem t10034_ok : checkTreeNode 11 72 7 [1,3,0,6,0,5,0,2,0,0] [] [] t10034 = true := by
  dsimp only [t10034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24927_ok,t24928_ok,t24929_ok,t24930_ok,t24931_ok,t24932_ok]
  decide +kernel
def t10033 : CertTree := (.branch false t24921 [(3,t24922),(4,t24923),(6,t24924),(8,t24925),(9,t24926)])
theorem t10033_ok : checkTreeNode 11 72 7 [1,3,6,0,0,5,0,2,0,0] [] [] t10033 = true := by
  dsimp only [t10033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24921_ok,t24922_ok,t24923_ok,t24924_ok,t24925_ok,t24926_ok]
  decide +kernel
def t10032 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t10032_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,2,0,0] [6] [] t10032 = true := by
  decide +kernel
def t3108 : CertTree := (.branch false t10032 [(2,t10033),(3,t10034),(4,t10035),(6,t10036),(8,t10037),(9,t10038)])
theorem t3108_ok : checkTreeNode 11 72 6 [1,3,0,0,0,5,0,2,0,0] [] [] t3108 = true := by
  dsimp only [t3108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10032_ok,t10033_ok,t10034_ok,t10035_ok,t10036_ok,t10037_ok,t10038_ok]
  decide +kernel
end Pure11L72
