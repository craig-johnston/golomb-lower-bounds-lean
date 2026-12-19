import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229735 : CertTree := (.conflictDup 2 4 6 8)
theorem t229735_ok : checkTreeNode 11 72 17 [2,11,6,14,1,9,16,4,3,5] [] [] t229735 = true := by
  decide +kernel
def t229734 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229734_ok : checkTreeNode 11 72 17 [2,11,6,14,1,9,0,4,3,5] [16] [] t229734 = true := by
  decide +kernel
def t228304 : CertTree := (.conflictDup 2 4 6 9)
theorem t228304_ok : checkTreeNode 11 72 16 [2,11,6,15,1,9,14,4,3,5] [] [] t228304 = true := by
  decide +kernel
def t228303 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228303_ok : checkTreeNode 11 72 16 [2,11,6,0,1,9,14,4,3,5] [15] [] t228303 = true := by
  decide +kernel
def t228302 : CertTree := (.branch false t229734 [(6,t229735)])
theorem t228302_ok : checkTreeNode 11 72 16 [2,11,6,14,1,9,0,4,3,5] [] [] t228302 = true := by
  dsimp only [t228302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229734_ok,t229735_ok]
  decide +kernel
def t225397 : CertTree := (.branch false t228303 [(3,t228304)])
theorem t225397_ok : checkTreeNode 11 72 15 [2,11,6,0,1,9,14,4,3,5] [] [] t225397 = true := by
  dsimp only [t225397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228303_ok,t228304_ok]
  decide +kernel
def t225396 : CertTree := (.advance 3 5 t228302)
theorem t225396_ok : checkTreeNode 11 72 15 [2,11,6,14,1,9,0,4,3,5] [] [] t225396 = true := by
  dsimp only [t225396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228302_ok]
  decide +kernel
def t225395 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t225395_ok : checkTreeNode 11 72 15 [2,11,6,0,1,9,0,4,3,5] [14] [] t225395 = true := by
  decide +kernel
def t219381 : CertTree := (.branch false t225395 [(3,t225396),(6,t225397)])
theorem t219381_ok : checkTreeNode 11 72 14 [2,11,6,0,1,9,0,4,3,5] [] [] t219381 = true := by
  dsimp only [t219381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225395_ok,t225396_ok,t225397_ok]
  decide +kernel
def t206053 : CertTree := (.advance 0 2 t219381)
theorem t206053_ok : checkTreeNode 11 72 13 [2,11,6,0,1,9,0,4,3,5] [] [] t206053 = true := by
  dsimp only [t206053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219381_ok]
  decide +kernel
def t206052 : CertTree := (.conflictDup 4 6 7 9)
theorem t206052_ok : checkTreeNode 11 72 13 [2,9,0,6,1,12,4,10,3,5] [] [] t206052 = true := by
  decide +kernel
def t206051 : CertTree := (.conflictDup 2 4 7 10)
theorem t206051_ok : checkTreeNode 11 72 13 [2,9,12,6,1,0,4,10,3,5] [] [] t206051 = true := by
  decide +kernel
def t206050 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206050_ok : checkTreeNode 11 72 13 [2,9,0,6,1,0,4,10,3,5] [12] [] t206050 = true := by
  decide +kernel
def t206049 : CertTree := (.conflictDup 5 7 7 10)
theorem t206049_ok : checkTreeNode 11 72 13 [2,11,8,0,1,4,12,7,3,6] [] [] t206049 = true := by
  decide +kernel
def t206048 : CertTree := (.conflictDup 0 2 3 5)
theorem t206048_ok : checkTreeNode 11 72 13 [2,11,8,12,1,4,0,7,3,6] [] [] t206048 = true := by
  decide +kernel
def t206047 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206047_ok : checkTreeNode 11 72 13 [2,11,8,0,1,4,0,7,3,6] [12] [] t206047 = true := by
  decide +kernel
def t206046 : CertTree := (.conflictDup 0 3 4 7)
theorem t206046_ok : checkTreeNode 11 72 13 [2,8,7,0,1,4,12,11,3,6] [] [] t206046 = true := by
  decide +kernel
def t206045 : CertTree := (.conflictDup 2 5 7 10)
theorem t206045_ok : checkTreeNode 11 72 13 [2,8,7,12,1,4,0,11,3,6] [] [] t206045 = true := by
  decide +kernel
def t206044 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206044_ok : checkTreeNode 11 72 13 [2,8,7,0,1,4,0,11,3,6] [12] [] t206044 = true := by
  decide +kernel
def t206043 : CertTree := (.conflictDup 0 3 4 7)
theorem t206043_ok : checkTreeNode 11 72 13 [2,6,9,0,1,4,12,11,3,7] [] [] t206043 = true := by
  decide +kernel
def t206042 : CertTree := (.conflictDup 2 4 7 10)
theorem t206042_ok : checkTreeNode 11 72 13 [2,6,9,12,1,4,0,11,3,7] [] [] t206042 = true := by
  decide +kernel
def t206041 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206041_ok : checkTreeNode 11 72 13 [2,6,9,0,1,4,0,11,3,7] [12] [] t206041 = true := by
  decide +kernel
def t181271 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t181271_ok : checkTreeNode 11 72 12 [2,0,6,0,1,9,11,4,3,5] [] [] t181271 = true := by
  decide +kernel
def t181270 : CertTree := (.conflictDup 3 5 7 10)
theorem t181270_ok : checkTreeNode 11 72 12 [2,0,6,11,1,9,0,4,3,5] [] [] t181270 = true := by
  decide +kernel
def t181269 : CertTree := (.advance 7 10 t206053)
theorem t181269_ok : checkTreeNode 11 72 12 [2,11,6,0,1,9,0,4,3,5] [] [] t181269 = true := by
  dsimp only [t181269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206053_ok]
  decide +kernel
def t181268 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181268_ok : checkTreeNode 11 72 12 [2,0,6,0,1,9,0,4,3,5] [11] [] t181268 = true := by
  decide +kernel
def t181267 : CertTree := (.conflictDup 3 6 7 10)
theorem t181267_ok : checkTreeNode 11 72 12 [2,0,9,6,1,11,4,10,3,5] [] [] t181267 = true := by
  decide +kernel
def t181266 : CertTree := (.conflictDup 0 2 7 9)
theorem t181266_ok : checkTreeNode 11 72 12 [2,11,9,6,1,0,4,10,3,5] [] [] t181266 = true := by
  decide +kernel
def t181265 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t181265_ok : checkTreeNode 11 72 12 [2,0,9,6,1,0,4,10,3,5] [11] [] t181265 = true := by
  decide +kernel
def t181264 : CertTree := (.branch false t206050 [(2,t206051),(5,t206052)])
theorem t181264_ok : checkTreeNode 11 72 12 [2,9,0,6,1,0,4,10,3,5] [] [] t181264 = true := by
  dsimp only [t181264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206050_ok,t206051_ok,t206052_ok]
  decide +kernel
def t181263 : CertTree := (.conflictDup 4 7 7 10)
theorem t181263_ok : checkTreeNode 11 72 12 [2,0,8,0,1,4,11,7,3,6] [] [] t181263 = true := by
  decide +kernel
def t181262 : CertTree := (.conflictDup 3 6 7 10)
theorem t181262_ok : checkTreeNode 11 72 12 [2,0,8,11,1,4,0,7,3,6] [] [] t181262 = true := by
  decide +kernel
def t181261 : CertTree := (.branch false t206047 [(3,t206048),(6,t206049)])
theorem t181261_ok : checkTreeNode 11 72 12 [2,11,8,0,1,4,0,7,3,6] [] [] t181261 = true := by
  dsimp only [t181261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206047_ok,t206048_ok,t206049_ok]
  decide +kernel
def t181260 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181260_ok : checkTreeNode 11 72 12 [2,0,8,0,1,4,0,7,3,6] [11] [] t181260 = true := by
  decide +kernel
def t181259 : CertTree := (.branch false t206044 [(3,t206045),(6,t206046)])
theorem t181259_ok : checkTreeNode 11 72 12 [2,8,7,0,1,4,0,11,3,6] [] [] t181259 = true := by
  dsimp only [t181259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206044_ok,t206045_ok,t206046_ok]
  decide +kernel
def t181258 : CertTree := (.conflictDup 1 3 5 7)
theorem t181258_ok : checkTreeNode 11 72 12 [2,8,7,0,1,4,11,0,3,6] [] [] t181258 = true := by
  decide +kernel
def t181257 : CertTree := (.dual 10000 [(294,p 0x1554739839ca),(1471,p 0x1544739839ca),(588,p 0xa9e39cc),(294,p 0x2639ce),(882,p 0x39ce)] [])
theorem t181257_ok : checkTreeNode 11 72 12 [2,8,7,11,1,4,0,0,3,6] [] [] t181257 = true := by
  decide +kernel
def t181256 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t181256_ok : checkTreeNode 11 72 12 [2,8,7,0,1,4,0,0,3,6] [11] [] t181256 = true := by
  decide +kernel
def t181255 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t181255_ok : checkTreeNode 11 72 12 [2,6,0,0,1,4,11,9,3,7] [] [] t181255 = true := by
  decide +kernel
def t181254 : CertTree := (.conflictDup 3 5 7 9)
theorem t181254_ok : checkTreeNode 11 72 12 [2,6,0,11,1,4,0,9,3,7] [] [] t181254 = true := by
  decide +kernel
def t181253 : CertTree := (.conflictDup 0 3 7 10)
theorem t181253_ok : checkTreeNode 11 72 12 [2,6,11,0,1,4,0,9,3,7] [] [] t181253 = true := by
  decide +kernel
def t181252 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181252_ok : checkTreeNode 11 72 12 [2,6,0,0,1,4,0,9,3,7] [11] [] t181252 = true := by
  decide +kernel
def t181251 : CertTree := (.branch false t206041 [(3,t206042),(6,t206043)])
theorem t181251_ok : checkTreeNode 11 72 12 [2,6,9,0,1,4,0,11,3,7] [] [] t181251 = true := by
  dsimp only [t181251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206041_ok,t206042_ok,t206043_ok]
  decide +kernel
def t181250 : CertTree := (.conflictDup 1 3 5 7)
theorem t181250_ok : checkTreeNode 11 72 12 [2,6,9,0,1,4,11,0,3,7] [] [] t181250 = true := by
  decide +kernel
def t181249 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c8),(858,p 0x153c739839ca),(571,p 0x4210)] [])
theorem t181249_ok : checkTreeNode 11 72 12 [2,6,9,11,1,4,0,0,3,7] [] [] t181249 = true := by
  decide +kernel
def t181248 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t181248_ok : checkTreeNode 11 72 12 [2,6,9,0,1,4,0,0,3,7] [11] [] t181248 = true := by
  decide +kernel
def t147734 : CertTree := (.branch false t181268 [(1,t181269),(3,t181270),(6,t181271)])
theorem t147734_ok : checkTreeNode 11 72 11 [2,0,6,0,1,9,0,4,3,5] [] [] t147734 = true := by
  dsimp only [t147734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181268_ok,t181269_ok,t181270_ok,t181271_ok]
  decide +kernel
def t147733 : CertTree := (.conflictDup 3 6 7 10)
theorem t147733_ok : checkTreeNode 11 72 11 [2,0,0,6,1,10,4,9,3,5] [] [] t147733 = true := by
  decide +kernel
def t147732 : CertTree := (.conflictDup 2 5 7 10)
theorem t147732_ok : checkTreeNode 11 72 11 [2,0,10,6,1,0,4,9,3,5] [] [] t147732 = true := by
  decide +kernel
def t147731 : CertTree := (.conflictDup 0 2 7 9)
theorem t147731_ok : checkTreeNode 11 72 11 [2,10,0,6,1,0,4,9,3,5] [] [] t147731 = true := by
  decide +kernel
def t147730 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147730_ok : checkTreeNode 11 72 11 [2,0,0,6,1,0,4,9,3,5] [10] [] t147730 = true := by
  decide +kernel
def t147729 : CertTree := (.branch false t181265 [(1,t181266),(5,t181267)])
theorem t147729_ok : checkTreeNode 11 72 11 [2,0,9,6,1,0,4,10,3,5] [] [] t147729 = true := by
  dsimp only [t147729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181265_ok,t181266_ok,t181267_ok]
  decide +kernel
def t147728 : CertTree := (.conflictDup 2 4 4 7)
theorem t147728_ok : checkTreeNode 11 72 11 [2,0,9,6,1,10,4,0,3,5] [] [] t147728 = true := by
  decide +kernel
def t147727 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147727_ok : checkTreeNode 11 72 11 [2,10,9,6,1,0,4,0,3,5] [] [] t147727 = true := by
  decide +kernel
def t147726 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147726_ok : checkTreeNode 11 72 11 [2,0,9,6,1,0,4,0,3,5] [10] [] t147726 = true := by
  decide +kernel
def t147725 : CertTree := (.advance 0 2 t181264)
theorem t147725_ok : checkTreeNode 11 72 11 [2,9,0,6,1,0,4,10,3,5] [] [] t147725 = true := by
  dsimp only [t147725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181264_ok]
  decide +kernel
def t147724 : CertTree := (.conflictDup 0 2 4 6)
theorem t147724_ok : checkTreeNode 11 72 11 [2,9,0,6,1,10,4,0,3,5] [] [] t147724 = true := by
  decide +kernel
def t147723 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t147723_ok : checkTreeNode 11 72 11 [2,9,10,6,1,0,4,0,3,5] [] [] t147723 = true := by
  decide +kernel
def t147722 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t147722_ok : checkTreeNode 11 72 11 [2,9,0,6,1,0,4,0,3,5] [10] [] t147722 = true := by
  decide +kernel
def t147721 : CertTree := (.conflictDup 1 3 7 9)
theorem t147721_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,4,10,3,5] [] [] t147721 = true := by
  decide +kernel
def t147720 : CertTree := (.conflictDup 0 3 4 7)
theorem t147720_ok : checkTreeNode 11 72 11 [2,7,6,0,1,10,4,0,3,5] [] [] t147720 = true := by
  decide +kernel
def t147719 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147719_ok : checkTreeNode 11 72 11 [2,7,6,10,1,0,4,0,3,5] [] [] t147719 = true := by
  decide +kernel
def t147718 : CertTree := (.dual 10003 [(667,p 0x2a520e54831478c41852082902),(333,p 0x2a520e44731468a41842082102),(167,p 0x2a520e3c73142908)] [])
theorem t147718_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,4,0,3,5] [10] [] t147718 = true := by
  decide +kernel
def t147717 : CertTree := (.conflictDup 4 6 7 9)
theorem t147717_ok : checkTreeNode 11 72 11 [2,5,0,0,1,10,4,8,3,6] [] [] t147717 = true := by
  decide +kernel
def t147716 : CertTree := (.conflictDup 3 5 7 9)
theorem t147716_ok : checkTreeNode 11 72 11 [2,5,0,10,1,0,4,8,3,6] [] [] t147716 = true := by
  decide +kernel
def t147715 : CertTree := (.conflictDup 0 3 7 10)
theorem t147715_ok : checkTreeNode 11 72 11 [2,5,10,0,1,0,4,8,3,6] [] [] t147715 = true := by
  decide +kernel
def t147714 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147714_ok : checkTreeNode 11 72 11 [2,5,0,0,1,0,4,8,3,6] [10] [] t147714 = true := by
  decide +kernel
def t147713 : CertTree := (.conflictDup 1 3 7 9)
theorem t147713_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,4,10,3,6] [] [] t147713 = true := by
  decide +kernel
def t147712 : CertTree := (.conflictDup 0 3 4 7)
theorem t147712_ok : checkTreeNode 11 72 11 [2,5,8,0,1,10,4,0,3,6] [] [] t147712 = true := by
  decide +kernel
def t147711 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t147711_ok : checkTreeNode 11 72 11 [2,5,8,10,1,0,4,0,3,6] [] [] t147711 = true := by
  decide +kernel
def t147710 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147710_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,4,0,3,6] [10] [] t147710 = true := by
  decide +kernel
def t147709 : CertTree := (.branch false t181260 [(1,t181261),(3,t181262),(6,t181263)])
theorem t147709_ok : checkTreeNode 11 72 11 [2,0,8,0,1,4,0,7,3,6] [] [] t147709 = true := by
  dsimp only [t147709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181260_ok,t181261_ok,t181262_ok,t181263_ok]
  decide +kernel
def t147708 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t147708_ok : checkTreeNode 11 72 11 [2,0,7,0,1,4,10,8,3,6] [] [] t147708 = true := by
  decide +kernel
def t147707 : CertTree := (.conflictDup 2 4 7 10)
theorem t147707_ok : checkTreeNode 11 72 11 [2,0,7,10,1,4,0,8,3,6] [] [] t147707 = true := by
  decide +kernel
def t147706 : CertTree := (.conflictDup 1 3 7 10)
theorem t147706_ok : checkTreeNode 11 72 11 [2,10,7,0,1,4,0,8,3,6] [] [] t147706 = true := by
  decide +kernel
def t147705 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147705_ok : checkTreeNode 11 72 11 [2,0,7,0,1,4,0,8,3,6] [10] [] t147705 = true := by
  decide +kernel
def t147704 : CertTree := (.branch false t181256 [(3,t181257),(6,t181258),(7,t181259)])
theorem t147704_ok : checkTreeNode 11 72 11 [2,8,7,0,1,4,0,0,3,6] [] [] t147704 = true := by
  dsimp only [t147704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181256_ok,t181257_ok,t181258_ok,t181259_ok]
  decide +kernel
def t147703 : CertTree := (.branch false t181252 [(2,t181253),(3,t181254),(6,t181255)])
theorem t147703_ok : checkTreeNode 11 72 11 [2,6,0,0,1,4,0,9,3,7] [] [] t147703 = true := by
  dsimp only [t147703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181252_ok,t181253_ok,t181254_ok,t181255_ok]
  decide +kernel
def t147702 : CertTree := (.branch false t181248 [(3,t181249),(6,t181250),(7,t181251)])
theorem t147702_ok : checkTreeNode 11 72 11 [2,6,9,0,1,4,0,0,3,7] [] [] t147702 = true := by
  dsimp only [t147702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181248_ok,t181249_ok,t181250_ok,t181251_ok]
  decide +kernel
def t108487 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t108487_ok : checkTreeNode 11 72 10 [2,0,6,0,1,0,9,4,3,5] [] [] t108487 = true := by
  decide +kernel
def t108486 : CertTree := (.advance 4 6 t147734)
theorem t108486_ok : checkTreeNode 11 72 10 [2,0,6,0,1,9,0,4,3,5] [] [] t108486 = true := by
  dsimp only [t108486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147734_ok]
  decide +kernel
def t108485 : CertTree := (.dual 10002 [(385,p 0x154c9314398818c3162882),(1153,p 0x99a318a18c40e1882),(1154,p 0x44d18c50a1082)] [])
theorem t108485_ok : checkTreeNode 11 72 10 [2,0,6,9,1,0,0,4,3,5] [] [] t108485 = true := by
  decide +kernel
def t108484 : CertTree := (.dual 4 [(1,p 0x133463142908),(1,p 0xf3463142908)] [])
theorem t108484_ok : checkTreeNode 11 72 10 [2,9,6,0,1,0,0,4,3,5] [] [] t108484 = true := by
  decide +kernel
def t108483 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t108483_ok : checkTreeNode 11 72 10 [2,0,6,0,1,0,0,4,3,5] [9] [] t108483 = true := by
  decide +kernel
def t108482 : CertTree := (.branch false t147730 [(1,t147731),(2,t147732),(5,t147733)])
theorem t108482_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,4,9,3,5] [] [] t108482 = true := by
  dsimp only [t108482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147730_ok,t147731_ok,t147732_ok,t147733_ok]
  decide +kernel
def t108481 : CertTree := (.dual 16 [(1,p 0x2a520e290614828a41079e3082),(1,p 0x842048a1082)] [])
theorem t108481_ok : checkTreeNode 11 72 10 [2,0,0,6,1,9,4,0,3,5] [] [] t108481 = true := by
  decide +kernel
def t108480 : CertTree := (.branch false t147726 [(1,t147727),(5,t147728),(7,t147729)])
theorem t108480_ok : checkTreeNode 11 72 10 [2,0,9,6,1,0,4,0,3,5] [] [] t108480 = true := by
  dsimp only [t108480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147726_ok,t147727_ok,t147728_ok,t147729_ok]
  decide +kernel
def t108479 : CertTree := (.branch false t147722 [(2,t147723),(5,t147724),(7,t147725)])
theorem t108479_ok : checkTreeNode 11 72 10 [2,9,0,6,1,0,4,0,3,5] [] [] t108479 = true := by
  dsimp only [t108479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147722_ok,t147723_ok,t147724_ok,t147725_ok]
  decide +kernel
def t108478 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108478_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,4,0,3,5] [9] [] t108478 = true := by
  decide +kernel
def t108477 : CertTree := (.branch false t147718 [(3,t147719),(5,t147720),(7,t147721)])
theorem t108477_ok : checkTreeNode 11 72 10 [2,7,6,0,1,0,4,0,3,5] [] [] t108477 = true := by
  dsimp only [t108477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147718_ok,t147719_ok,t147720_ok,t147721_ok]
  decide +kernel
def t108476 : CertTree := (.conflictDup 0 3 6 8)
theorem t108476_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,4,9,3,7] [] [] t108476 = true := by
  decide +kernel
def t108475 : CertTree := (.conflictDup 4 6 8 10)
theorem t108475_ok : checkTreeNode 11 72 10 [2,6,5,0,1,9,4,0,3,7] [] [] t108475 = true := by
  decide +kernel
def t108474 : CertTree := (.conflictDup 3 5 8 10)
theorem t108474_ok : checkTreeNode 11 72 10 [2,6,5,9,1,0,4,0,3,7] [] [] t108474 = true := by
  decide +kernel
def t108473 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t108473_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,4,0,3,7] [9] [] t108473 = true := by
  decide +kernel
def t108472 : CertTree := (.branch false t147714 [(2,t147715),(3,t147716),(5,t147717)])
theorem t108472_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,4,8,3,6] [] [] t108472 = true := by
  dsimp only [t108472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147714_ok,t147715_ok,t147716_ok,t147717_ok]
  decide +kernel
def t108471 : CertTree := (.branch false t147710 [(3,t147711),(5,t147712),(7,t147713)])
theorem t108471_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,4,0,3,6] [] [] t108471 = true := by
  dsimp only [t108471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147710_ok,t147711_ok,t147712_ok,t147713_ok]
  decide +kernel
def t108470 : CertTree := (.advance 7 9 t147709)
theorem t108470_ok : checkTreeNode 11 72 10 [2,0,8,0,1,4,0,7,3,6] [] [] t108470 = true := by
  dsimp only [t108470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147709_ok]
  decide +kernel
def t108469 : CertTree := (.branch false t147705 [(1,t147706),(3,t147707),(6,t147708)])
theorem t108469_ok : checkTreeNode 11 72 10 [2,0,7,0,1,4,0,8,3,6] [] [] t108469 = true := by
  dsimp only [t108469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147705_ok,t147706_ok,t147707_ok,t147708_ok]
  decide +kernel
def t108468 : CertTree := (.advance 0 2 t147704)
theorem t108468_ok : checkTreeNode 11 72 10 [2,8,7,0,1,4,0,0,3,6] [] [] t108468 = true := by
  dsimp only [t108468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147704_ok]
  decide +kernel
def t108467 : CertTree := (.advance 8 10 t147703)
theorem t108467_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,0,9,3,7] [] [] t108467 = true := by
  dsimp only [t108467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147703_ok]
  decide +kernel
def t108466 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t108466_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,9,0,3,7] [] [] t108466 = true := by
  decide +kernel
def t108465 : CertTree := (.conflictDup 3 5 8 10)
theorem t108465_ok : checkTreeNode 11 72 10 [2,6,0,9,1,4,0,0,3,7] [] [] t108465 = true := by
  decide +kernel
def t108464 : CertTree := (.advance 8 10 t147702)
theorem t108464_ok : checkTreeNode 11 72 10 [2,6,9,0,1,4,0,0,3,7] [] [] t108464 = true := by
  dsimp only [t108464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147702_ok]
  decide +kernel
def t108463 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108463_ok : checkTreeNode 11 72 10 [2,6,0,0,1,4,0,0,3,7] [9] [] t108463 = true := by
  decide +kernel
def t69032 : CertTree := (.branch false t108483 [(1,t108484),(3,t108485),(5,t108486),(6,t108487)])
theorem t69032_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,0,4,3,5] [] [] t69032 = true := by
  dsimp only [t69032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108483_ok,t108484_ok,t108485_ok,t108486_ok,t108487_ok]
  decide +kernel
def t69031 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69031_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,8,4,3,6] [] [] t69031 = true := by
  decide +kernel
def t69030 : CertTree := (.conflictDup 4 6 8 10)
theorem t69030_ok : checkTreeNode 11 72 9 [2,0,5,0,1,8,0,4,3,6] [] [] t69030 = true := by
  decide +kernel
def t69029 : CertTree := (.conflictDup 3 5 8 10)
theorem t69029_ok : checkTreeNode 11 72 9 [2,0,5,8,1,0,0,4,3,6] [] [] t69029 = true := by
  decide +kernel
def t69028 : CertTree := (.conflictDup 1 3 7 10)
theorem t69028_ok : checkTreeNode 11 72 9 [2,8,5,0,1,0,0,4,3,6] [] [] t69028 = true := by
  decide +kernel
def t69027 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t69027_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,0,4,3,6] [8] [] t69027 = true := by
  decide +kernel
def t69026 : CertTree := (.branch false t108478 [(1,t108479),(2,t108480),(5,t108481),(7,t108482)])
theorem t69026_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,4,0,3,5] [] [] t69026 = true := by
  dsimp only [t69026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108478_ok,t108479_ok,t108480_ok,t108481_ok,t108482_ok]
  decide +kernel
def t69025 : CertTree := (.advance 0 2 t108477)
theorem t69025_ok : checkTreeNode 11 72 9 [2,7,6,0,1,0,4,0,3,5] [] [] t69025 = true := by
  dsimp only [t69025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108477_ok]
  decide +kernel
def t69024 : CertTree := (.branch false t108473 [(3,t108474),(5,t108475),(7,t108476)])
theorem t69024_ok : checkTreeNode 11 72 9 [2,6,5,0,1,0,4,0,3,7] [] [] t69024 = true := by
  dsimp only [t69024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108473_ok,t108474_ok,t108475_ok,t108476_ok]
  decide +kernel
def t69023 : CertTree := (.advance 8 10 t108472)
theorem t69023_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,4,8,3,6] [] [] t69023 = true := by
  dsimp only [t69023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108472_ok]
  decide +kernel
def t69022 : CertTree := (.conflictDup 4 6 8 10)
theorem t69022_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,4,0,3,6] [] [] t69022 = true := by
  decide +kernel
def t69021 : CertTree := (.conflictDup 3 5 8 10)
theorem t69021_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,4,0,3,6] [] [] t69021 = true := by
  decide +kernel
def t69020 : CertTree := (.advance 8 10 t108471)
theorem t69020_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,4,0,3,6] [] [] t69020 = true := by
  dsimp only [t69020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108471_ok]
  decide +kernel
def t69019 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69019_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,4,0,3,6] [8] [] t69019 = true := by
  decide +kernel
def t69018 : CertTree := (.conflictDup 1 3 8 10)
theorem t69018_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,4,0,3,8] [] [] t69018 = true := by
  decide +kernel
def t69017 : CertTree := (.conflictDup 1 3 7 9)
theorem t69017_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,4,8,3,0] [] [] t69017 = true := by
  decide +kernel
def t69016 : CertTree := (.conflictDup 0 3 4 7)
theorem t69016_ok : checkTreeNode 11 72 9 [2,5,6,0,1,8,4,0,3,0] [] [] t69016 = true := by
  decide +kernel
def t69015 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t69015_ok : checkTreeNode 11 72 9 [2,5,6,8,1,0,4,0,3,0] [] [] t69015 = true := by
  decide +kernel
def t69014 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t69014_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,4,0,3,0] [8] [] t69014 = true := by
  decide +kernel
def t69013 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t69013_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,8,7,3,6] [] [] t69013 = true := by
  decide +kernel
def t69012 : CertTree := (.conflictDup 3 5 8 10)
theorem t69012_ok : checkTreeNode 11 72 9 [2,0,0,8,1,4,0,7,3,6] [] [] t69012 = true := by
  decide +kernel
def t69011 : CertTree := (.advance 8 10 t108470)
theorem t69011_ok : checkTreeNode 11 72 9 [2,0,8,0,1,4,0,7,3,6] [] [] t69011 = true := by
  dsimp only [t69011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108470_ok]
  decide +kernel
def t69010 : CertTree := (.conflictDup 0 2 7 9)
theorem t69010_ok : checkTreeNode 11 72 9 [2,8,0,0,1,4,0,7,3,6] [] [] t69010 = true := by
  decide +kernel
def t69009 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t69009_ok : checkTreeNode 11 72 9 [2,0,0,0,1,4,0,7,3,6] [8] [] t69009 = true := by
  decide +kernel
def t69008 : CertTree := (.advance 8 10 t108469)
theorem t69008_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,0,8,3,6] [] [] t69008 = true := by
  dsimp only [t69008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108469_ok]
  decide +kernel
def t69007 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t69007_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,8,0,3,6] [] [] t69007 = true := by
  decide +kernel
def t69006 : CertTree := (.conflictDup 3 5 8 10)
theorem t69006_ok : checkTreeNode 11 72 9 [2,0,7,8,1,4,0,0,3,6] [] [] t69006 = true := by
  decide +kernel
def t69005 : CertTree := (.advance 8 10 t108468)
theorem t69005_ok : checkTreeNode 11 72 9 [2,8,7,0,1,4,0,0,3,6] [] [] t69005 = true := by
  dsimp only [t69005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108468_ok]
  decide +kernel
def t69004 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t69004_ok : checkTreeNode 11 72 9 [2,0,7,0,1,4,0,0,3,6] [8] [] t69004 = true := by
  decide +kernel
def t69003 : CertTree := (.dual 9998 [(769,p 0x1528e614728f18831a3082),(1154,p 0xa1082)] [])
theorem t69003_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,0,8,3,7] [] [] t69003 = true := by
  decide +kernel
def t69002 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c831a2882),(333,p 0xa94838b14830e1882)] [])
theorem t69002_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,8,0,3,7] [] [] t69002 = true := by
  decide +kernel
def t69001 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t69001_ok : checkTreeNode 11 72 9 [2,0,6,8,1,4,0,0,3,7] [] [] t69001 = true := by
  decide +kernel
def t69000 : CertTree := (.conflictDup 0 2 8 10)
theorem t69000_ok : checkTreeNode 11 72 9 [2,8,6,0,1,4,0,0,3,7] [] [] t69000 = true := by
  decide +kernel
def t68999 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68999_ok : checkTreeNode 11 72 9 [2,0,6,0,1,4,0,0,3,7] [8] [] t68999 = true := by
  decide +kernel
def t68998 : CertTree := (.branch false t108463 [(2,t108464),(3,t108465),(6,t108466),(7,t108467)])
theorem t68998_ok : checkTreeNode 11 72 9 [2,6,0,0,1,4,0,0,3,7] [] [] t68998 = true := by
  dsimp only [t68998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108463_ok,t108464_ok,t108465_ok,t108466_ok,t108467_ok]
  decide +kernel
def t37367 : CertTree := (.advance 8 10 t69032)
theorem t37367_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,0,4,3,5] [] [] t37367 = true := by
  dsimp only [t37367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69032_ok]
  decide +kernel
def t37366 : CertTree := (.branch false t69027 [(1,t69028),(3,t69029),(5,t69030),(6,t69031)])
theorem t37366_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,0,4,3,6] [] [] t37366 = true := by
  dsimp only [t37366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69027_ok,t69028_ok,t69029_ok,t69030_ok,t69031_ok]
  decide +kernel
def t37365 : CertTree := (.advance 8 10 t69026)
theorem t37365_ok : checkTreeNode 11 72 8 [2,0,0,6,1,0,4,0,3,5] [] [] t37365 = true := by
  dsimp only [t37365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69026_ok]
  decide +kernel
def t37364 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37364_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,4,7,3,5] [] [] t37364 = true := by
  decide +kernel
def t37363 : CertTree := (.conflictDup 4 6 8 10)
theorem t37363_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,4,0,3,5] [] [] t37363 = true := by
  decide +kernel
def t37362 : CertTree := (.conflictDup 3 5 8 10)
theorem t37362_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,4,0,3,5] [] [] t37362 = true := by
  decide +kernel
def t37361 : CertTree := (.advance 8 10 t69025)
theorem t37361_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,4,0,3,5] [] [] t37361 = true := by
  dsimp only [t37361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69025_ok]
  decide +kernel
def t37360 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37360_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,4,0,3,5] [7] [] t37360 = true := by
  decide +kernel
def t37359 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37359_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,4,7,3,6] [] [] t37359 = true := by
  decide +kernel
def t37358 : CertTree := (.dual 9998 [(385,p 0x2a520e290614828f1c831a3082),(384,p 0x2a520e290614828f1c83162882),(769,p 0x21080e1882)] [])
theorem t37358_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,4,0,3,6] [] [] t37358 = true := by
  decide +kernel
def t37357 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882),(833,p 0x4210)] [])
theorem t37357_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,4,0,3,6] [] [] t37357 = true := by
  decide +kernel
def t37356 : CertTree := (.conflictDup 0 2 8 10)
theorem t37356_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,4,0,3,6] [] [] t37356 = true := by
  decide +kernel
def t37355 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37355_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,4,0,3,6] [7] [] t37355 = true := by
  decide +kernel
def t37354 : CertTree := (.advance 0 2 t69024)
theorem t37354_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,4,0,3,7] [] [] t37354 = true := by
  dsimp only [t37354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69024_ok]
  decide +kernel
def t37353 : CertTree := (.conflictDup 1 3 6 8)
theorem t37353_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,4,7,3,0] [] [] t37353 = true := by
  decide +kernel
def t37352 : CertTree := (.conflictDup 1 3 5 7)
theorem t37352_ok : checkTreeNode 11 72 8 [2,6,5,0,1,7,4,0,3,0] [] [] t37352 = true := by
  decide +kernel
def t37351 : CertTree := (.conflictDup 0 2 3 5)
theorem t37351_ok : checkTreeNode 11 72 8 [2,6,5,7,1,0,4,0,3,0] [] [] t37351 = true := by
  decide +kernel
def t37350 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37350_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,4,0,3,0] [7] [] t37350 = true := by
  decide +kernel
def t37349 : CertTree := (.branch false t69019 [(2,t69020),(3,t69021),(5,t69022),(7,t69023)])
theorem t37349_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,4,0,3,6] [] [] t37349 = true := by
  dsimp only [t37349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69019_ok,t69020_ok,t69021_ok,t69022_ok,t69023_ok]
  decide +kernel
def t37348 : CertTree := (.branch false t69014 [(3,t69015),(5,t69016),(7,t69017),(9,t69018)])
theorem t37348_ok : checkTreeNode 11 72 8 [2,5,6,0,1,0,4,0,3,0] [] [] t37348 = true := by
  dsimp only [t37348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69014_ok,t69015_ok,t69016_ok,t69017_ok,t69018_ok]
  decide +kernel
def t37347 : CertTree := (.branch false t69009 [(1,t69010),(2,t69011),(3,t69012),(6,t69013)])
theorem t37347_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,0,7,3,6] [] [] t37347 = true := by
  dsimp only [t37347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69009_ok,t69010_ok,t69011_ok,t69012_ok,t69013_ok]
  decide +kernel
def t37346 : CertTree := (.dual 9999 [(625,p 0x54a41c520c29051e79a3082),(208,p 0x54a41c520c29051e58e1882),(834,p 0x38a1082)] [])
theorem t37346_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,7,0,3,6] [] [] t37346 = true := by
  decide +kernel
def t37345 : CertTree := (.dual 9999 [(357,p 0x55528e614728a39079a3082),(714,p 0x153c739848a1082),(1965,p 0x44739c48a1082),(535,p 0x111ce70a1082)] [])
theorem t37345_ok : checkTreeNode 11 72 8 [2,0,0,7,1,4,0,0,3,6] [] [] t37345 = true := by
  decide +kernel
def t37344 : CertTree := (.branch false t69004 [(1,t69005),(3,t69006),(6,t69007),(7,t69008)])
theorem t37344_ok : checkTreeNode 11 72 8 [2,0,7,0,1,4,0,0,3,6] [] [] t37344 = true := by
  dsimp only [t37344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69004_ok,t69005_ok,t69006_ok,t69007_ok,t69008_ok]
  decide +kernel
def t37343 : CertTree := (.conflictDup 0 2 8 10)
theorem t37343_ok : checkTreeNode 11 72 8 [2,7,0,0,1,4,0,0,3,6] [] [] t37343 = true := by
  decide +kernel
def t37342 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t37342_ok : checkTreeNode 11 72 8 [2,0,0,0,1,4,0,0,3,6] [7] [] t37342 = true := by
  decide +kernel
def t37341 : CertTree := (.branch false t68999 [(1,t69000),(3,t69001),(6,t69002),(7,t69003)])
theorem t37341_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,0,0,3,7] [] [] t37341 = true := by
  dsimp only [t37341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68999_ok,t69000_ok,t69001_ok,t69002_ok,t69003_ok]
  decide +kernel
def t37340 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t37340_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,0,7,3,0] [] [] t37340 = true := by
  decide +kernel
def t37339 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t37339_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,7,0,3,0] [] [] t37339 = true := by
  decide +kernel
def t37338 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t37338_ok : checkTreeNode 11 72 8 [2,0,6,7,1,4,0,0,3,0] [] [] t37338 = true := by
  decide +kernel
def t37337 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t37337_ok : checkTreeNode 11 72 8 [2,7,6,0,1,4,0,0,3,0] [] [] t37337 = true := by
  decide +kernel
def t37336 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t37336_ok : checkTreeNode 11 72 8 [2,0,6,0,1,4,0,0,3,0] [7] [] t37336 = true := by
  decide +kernel
def t37335 : CertTree := (.advance 0 2 t68998)
theorem t37335_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,0,0,3,7] [] [] t37335 = true := by
  dsimp only [t37335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68998_ok]
  decide +kernel
def t37334 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d34518828c2),(6,p 0x5294)] [])
theorem t37334_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,0,7,3,0] [] [] t37334 = true := by
  decide +kernel
def t37333 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t37333_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,7,0,3,0] [] [] t37333 = true := by
  decide +kernel
def t37332 : CertTree := (.conflictDup 0 2 3 5)
theorem t37332_ok : checkTreeNode 11 72 8 [2,6,0,7,1,4,0,0,3,0] [] [] t37332 = true := by
  decide +kernel
def t37331 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t37331_ok : checkTreeNode 11 72 8 [2,6,7,0,1,4,0,0,3,0] [] [] t37331 = true := by
  decide +kernel
def t37330 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t37330_ok : checkTreeNode 11 72 8 [2,6,0,0,1,4,0,0,3,0] [7] [] t37330 = true := by
  decide +kernel
def t17506 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17506_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,6,4,3,5] [] [] t17506 = true := by
  decide +kernel
def t17505 : CertTree := (.conflictDup 4 6 7 9)
theorem t17505_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,0,4,3,5] [] [] t17505 = true := by
  decide +kernel
def t17504 : CertTree := (.conflictDup 3 5 7 9)
theorem t17504_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,0,4,3,5] [] [] t17504 = true := by
  decide +kernel
def t17503 : CertTree := (.advance 7 9 t37367)
theorem t17503_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,0,4,3,5] [] [] t17503 = true := by
  dsimp only [t17503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37367_ok]
  decide +kernel
def t17502 : CertTree := (.conflictDup 0 2 8 10)
theorem t17502_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,0,4,3,5] [] [] t17502 = true := by
  decide +kernel
def t17501 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17501_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,0,4,3,5] [6] [] t17501 = true := by
  decide +kernel
def t17500 : CertTree := (.advance 7 9 t37366)
theorem t17500_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,4,3,6] [] [] t17500 = true := by
  dsimp only [t17500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37366_ok]
  decide +kernel
def t17499 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17499_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,6,4,3,0] [] [] t17499 = true := by
  decide +kernel
def t17498 : CertTree := (.conflictDup 4 6 7 9)
theorem t17498_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,0,4,3,0] [] [] t17498 = true := by
  decide +kernel
def t17497 : CertTree := (.conflictDup 3 5 7 9)
theorem t17497_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,0,4,3,0] [] [] t17497 = true := by
  decide +kernel
def t17496 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t17496_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,0,4,3,0] [] [] t17496 = true := by
  decide +kernel
def t17495 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17495_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,4,3,0] [6] [] t17495 = true := by
  decide +kernel
def t17494 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17494_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,6,3,5] [] [] t17494 = true := by
  decide +kernel
def t17493 : CertTree := (.dual 9998 [(735,p 0x54a41c520c2905227962882),(147,p 0x1321071638a1082),(147,p 0x1238a1082),(1618,p 0x38a1082),(147,p 0xa1082)] [])
theorem t17493_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,4,0,3,5] [] [] t17493 = true := by
  decide +kernel
def t17492 : CertTree := (.advance 3 5 t37365)
theorem t17492_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,4,0,3,5] [] [] t17492 = true := by
  dsimp only [t17492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37365_ok]
  decide +kernel
def t17491 : CertTree := (.branch false t37360 [(1,t37361),(3,t37362),(5,t37363),(7,t37364)])
theorem t17491_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,4,0,3,5] [] [] t17491 = true := by
  dsimp only [t17491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37360_ok,t37361_ok,t37362_ok,t37363_ok,t37364_ok]
  decide +kernel
def t17490 : CertTree := (.conflictDup 0 2 8 10)
theorem t17490_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,4,0,3,5] [] [] t17490 = true := by
  decide +kernel
def t17489 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t17489_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,4,0,3,5] [6] [] t17489 = true := by
  decide +kernel
def t17488 : CertTree := (.branch false t37355 [(1,t37356),(3,t37357),(5,t37358),(7,t37359)])
theorem t17488_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,4,0,3,6] [] [] t17488 = true := by
  dsimp only [t17488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37355_ok,t37356_ok,t37357_ok,t37358_ok,t37359_ok]
  decide +kernel
def t17487 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17487_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,4,6,3,0] [] [] t17487 = true := by
  decide +kernel
def t17486 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t17486_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,4,0,3,0] [] [] t17486 = true := by
  decide +kernel
def t17485 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17485_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,4,0,3,0] [] [] t17485 = true := by
  decide +kernel
def t17484 : CertTree := (.branch false t37350 [(3,t37351),(5,t37352),(7,t37353),(9,t37354)])
theorem t17484_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,4,0,3,0] [] [] t17484 = true := by
  dsimp only [t17484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37350_ok,t37351_ok,t37352_ok,t37353_ok,t37354_ok]
  decide +kernel
def t17483 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17483_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,4,0,3,0] [6] [] t17483 = true := by
  decide +kernel
def t17482 : CertTree := (.advance 0 2 t37349)
theorem t17482_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,4,0,3,6] [] [] t17482 = true := by
  dsimp only [t17482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37349_ok]
  decide +kernel
def t17481 : CertTree := (.dual 10001 [(312,p 0x15294914a40a51c992628f2c518828c2),(313,p 0x15294914a40a51c78e628b2c318818c2),(1875,p 0xa94a48a52078c628b1c318818c2),(938,p 0x54a5242908)] [])
theorem t17481_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,4,6,3,0] [] [] t17481 = true := by
  decide +kernel
def t17480 : CertTree := (.conflictDup 0 2 4 6)
theorem t17480_ok : checkTreeNode 11 72 7 [2,5,0,0,1,6,4,0,3,0] [] [] t17480 = true := by
  decide +kernel
def t17479 : CertTree := (.conflictDup 0 2 3 5)
theorem t17479_ok : checkTreeNode 11 72 7 [2,5,0,6,1,0,4,0,3,0] [] [] t17479 = true := by
  decide +kernel
def t17478 : CertTree := (.advance 0 2 t37348)
theorem t17478_ok : checkTreeNode 11 72 7 [2,5,6,0,1,0,4,0,3,0] [] [] t17478 = true := by
  dsimp only [t17478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37348_ok]
  decide +kernel
def t17477 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17477_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,4,0,3,0] [6] [] t17477 = true := by
  decide +kernel
def t17476 : CertTree := (.branch false t37342 [(1,t37343),(2,t37344),(3,t37345),(6,t37346),(7,t37347)])
theorem t17476_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,0,0,3,6] [] [] t17476 = true := by
  dsimp only [t17476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37342_ok,t37343_ok,t37344_ok,t37345_ok,t37346_ok,t37347_ok]
  decide +kernel
def t17475 : CertTree := (.dual 9998 [(714,p 0x2a529229482a51cc28e52269a3082),(1429,p 0x54a52438a1082)] [])
theorem t17475_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,0,6,3,0] [] [] t17475 = true := by
  decide +kernel
def t17474 : CertTree := (.dual 10005 [(556,p 0x2a529254a41c520c29051e69a3082),(555,p 0x2a529229081a38e1882),(556,p 0x2a529229081638e1882),(3333,p 0x5294)] [])
theorem t17474_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,6,0,3,0] [] [] t17474 = true := by
  decide +kernel
def t17473 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t17473_ok : checkTreeNode 11 72 7 [2,0,0,6,1,4,0,0,3,0] [] [] t17473 = true := by
  decide +kernel
def t17472 : CertTree := (.branch false t37336 [(1,t37337),(3,t37338),(6,t37339),(7,t37340),(9,t37341)])
theorem t17472_ok : checkTreeNode 11 72 7 [2,0,6,0,1,4,0,0,3,0] [] [] t17472 = true := by
  dsimp only [t17472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37336_ok,t37337_ok,t37338_ok,t37339_ok,t37340_ok,t37341_ok]
  decide +kernel
def t17471 : CertTree := (.branch false t37330 [(2,t37331),(3,t37332),(6,t37333),(7,t37334),(9,t37335)])
theorem t17471_ok : checkTreeNode 11 72 7 [2,6,0,0,1,4,0,0,3,0] [] [] t17471 = true := by
  dsimp only [t17471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37330_ok,t37331_ok,t37332_ok,t37333_ok,t37334_ok,t37335_ok]
  decide +kernel
def t17470 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t17470_ok : checkTreeNode 11 72 7 [2,0,0,0,1,4,0,0,3,0] [6] [] t17470 = true := by
  decide +kernel
def t6209 : CertTree := (.branch false t17501 [(1,t17502),(2,t17503),(3,t17504),(5,t17505),(6,t17506)])
theorem t6209_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,4,3,5] [] [] t6209 = true := by
  dsimp only [t6209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17501_ok,t17502_ok,t17503_ok,t17504_ok,t17505_ok,t17506_ok]
  decide +kernel
def t6208 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6208_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,5,4,3,0] [] [] t6208 = true := by
  decide +kernel
def t6207 : CertTree := (.dual 40 [(1,p 0x2a529229482a51cc28e52269a3082),(1,p 0x2a529229482a51cc28e52269a2882),(1,p 0x2a529229482a49cc24e52269a2882),(6,p 0x54a52438a1082),(12,p 0x5294)] [])
theorem t6207_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,0,4,3,0] [] [] t6207 = true := by
  decide +kernel
def t6206 : CertTree := (.dual 10005 [(556,p 0x2a529229482a99262883106962882),(1111,p 0x2a529229482668c628631058e1082),(2222,p 0xa5281084),(2222,p 0x5294)] [])
theorem t6206_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,0,4,3,0] [] [] t6206 = true := by
  decide +kernel
def t6205 : CertTree := (.branch false t17495 [(1,t17496),(3,t17497),(5,t17498),(6,t17499),(9,t17500)])
theorem t6205_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,0,4,3,0] [] [] t6205 = true := by
  dsimp only [t6205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17495_ok,t17496_ok,t17497_ok,t17498_ok,t17499_ok,t17500_ok]
  decide +kernel
def t6204 : CertTree := (.conflictDup 0 2 7 9)
theorem t6204_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,0,4,3,0] [] [] t6204 = true := by
  decide +kernel
def t6203 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6203_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,4,3,0] [5] [] t6203 = true := by
  decide +kernel
def t6202 : CertTree := (.branch false t17489 [(1,t17490),(2,t17491),(3,t17492),(5,t17493),(7,t17494)])
theorem t6202_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,0,3,5] [] [] t6202 = true := by
  dsimp only [t6202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17489_ok,t17490_ok,t17491_ok,t17492_ok,t17493_ok,t17494_ok]
  decide +kernel
def t6201 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6201_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,5,3,0] [] [] t6201 = true := by
  decide +kernel
def t6200 : CertTree := (.dual 10003 [(448,p 0x2a529254a41c520c29051e79e3882),(385,p 0x2a529254a41c520c29051e58e1882),(525,p 0x1529491238e1082),(154,p 0x54a52438e1082),(525,p 0x1529490a1082),(2593,p 0x5294)] [])
theorem t6200_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,4,0,3,0] [] [] t6200 = true := by
  decide +kernel
def t6199 : CertTree := (.dual 10000 [(1111,p 0x2a529254a41c99062873105962882),(5556,p 0x5294)] [])
theorem t6199_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,4,0,3,0] [] [] t6199 = true := by
  decide +kernel
def t6198 : CertTree := (.branch false t17483 [(1,t17484),(3,t17485),(5,t17486),(7,t17487),(9,t17488)])
theorem t6198_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,4,0,3,0] [] [] t6198 = true := by
  dsimp only [t6198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17483_ok,t17484_ok,t17485_ok,t17486_ok,t17487_ok,t17488_ok]
  decide +kernel
def t6197 : CertTree := (.branch false t17477 [(2,t17478),(3,t17479),(5,t17480),(7,t17481),(9,t17482)])
theorem t6197_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,4,0,3,0] [] [] t6197 = true := by
  dsimp only [t6197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17477_ok,t17478_ok,t17479_ok,t17480_ok,t17481_ok,t17482_ok]
  decide +kernel
def t6196 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t6196_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,4,0,3,0] [5] [] t6196 = true := by
  decide +kernel
def t6195 : CertTree := (.branch false t17470 [(1,t17471),(2,t17472),(3,t17473),(6,t17474),(7,t17475),(9,t17476)])
theorem t6195_ok : checkTreeNode 11 72 6 [2,0,0,0,1,4,0,0,3,0] [] [] t6195 = true := by
  dsimp only [t6195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17470_ok,t17471_ok,t17472_ok,t17473_ok,t17474_ok,t17475_ok,t17476_ok]
  decide +kernel
def t1725 : CertTree := (.dual 30 [(1,p 0x55555520c51e6962882),(2,p 0x5555511cc51a5922082),(2,p 0x5553cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t1725_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,0,0,0,3] [4] [] t1725 = true := by
  decide +kernel
def t1723 : CertTree := (.branch false t6203 [(1,t6204),(2,t6205),(3,t6206),(5,t6207),(6,t6208),(9,t6209)])
theorem t1723_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,0,4,3,0] [] [] t1723 = true := by
  dsimp only [t1723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6203_ok,t6204_ok,t6205_ok,t6206_ok,t6207_ok,t6208_ok,t6209_ok]
  decide +kernel
def t1722 : CertTree := (.branch false t6196 [(1,t6197),(2,t6198),(3,t6199),(5,t6200),(7,t6201),(9,t6202)])
theorem t1722_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,4,0,3,0] [] [] t1722 = true := by
  dsimp only [t1722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6196_ok,t6197_ok,t6198_ok,t6199_ok,t6200_ok,t6201_ok,t6202_ok]
  decide +kernel
def t1721 : CertTree := (.advance 4 6 t6195)
theorem t1721_ok : checkTreeNode 11 72 5 [2,0,0,0,1,4,0,0,3,0] [] [] t1721 = true := by
  dsimp only [t1721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6195_ok]
  decide +kernel
end Pure11L72
