import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227586 : CertTree := (.conflictDup 1 4 6 10)
theorem t227586_ok : checkTreeNode 11 72 16 [5,1,15,9,2,12,8,10,3,4] [] [] t227586 = true := by
  decide +kernel
def t227585 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227585_ok : checkTreeNode 11 72 16 [5,1,0,9,2,12,8,10,3,4] [15] [] t227585 = true := by
  decide +kernel
def t227584 : CertTree := (.conflictDup 2 4 7 10)
theorem t227584_ok : checkTreeNode 11 72 16 [5,1,13,9,2,10,8,15,3,4] [] [] t227584 = true := by
  decide +kernel
def t227583 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227583_ok : checkTreeNode 11 72 16 [5,1,13,9,2,10,8,0,3,4] [15] [] t227583 = true := by
  decide +kernel
def t224113 : CertTree := (.branch false t227585 [(2,t227586)])
theorem t224113_ok : checkTreeNode 11 72 15 [5,1,0,9,2,12,8,10,3,4] [] [] t224113 = true := by
  dsimp only [t224113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227585_ok,t227586_ok]
  decide +kernel
def t224112 : CertTree := (.branch false t227583 [(7,t227584)])
theorem t224112_ok : checkTreeNode 11 72 15 [5,1,13,9,2,10,8,0,3,4] [] [] t224112 = true := by
  dsimp only [t224112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227583_ok,t227584_ok]
  decide +kernel
def t224111 : CertTree := (.conflictDup 0 3 7 10)
theorem t224111_ok : checkTreeNode 11 72 15 [5,1,14,8,2,9,12,13,3,4] [] [] t224111 = true := by
  decide +kernel
def t224110 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224110_ok : checkTreeNode 11 72 15 [5,1,0,8,2,9,12,13,3,4] [14] [] t224110 = true := by
  decide +kernel
def t215900 : CertTree := (.conflictDup 3 5 7 10)
theorem t215900_ok : checkTreeNode 11 72 14 [5,1,0,13,2,10,9,8,3,4] [] [] t215900 = true := by
  decide +kernel
def t215899 : CertTree := (.conflictDup 0 3 5 7)
theorem t215899_ok : checkTreeNode 11 72 14 [5,1,13,0,2,10,9,8,3,4] [] [] t215899 = true := by
  decide +kernel
def t215898 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t215898_ok : checkTreeNode 11 72 14 [5,1,0,0,2,10,9,8,3,4] [13] [] t215898 = true := by
  decide +kernel
def t215897 : CertTree := (.conflictDup 4 6 7 10)
theorem t215897_ok : checkTreeNode 11 72 14 [5,1,0,10,2,13,9,8,3,4] [] [] t215897 = true := by
  decide +kernel
def t215896 : CertTree := (.conflictDup 1 4 6 10)
theorem t215896_ok : checkTreeNode 11 72 14 [5,1,13,10,2,0,9,8,3,4] [] [] t215896 = true := by
  decide +kernel
def t215895 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215895_ok : checkTreeNode 11 72 14 [5,1,0,10,2,0,9,8,3,4] [13] [] t215895 = true := by
  decide +kernel
def t215894 : CertTree := (.conflictDup 3 6 6 8)
theorem t215894_ok : checkTreeNode 11 72 14 [5,1,0,10,2,9,8,13,3,4] [] [] t215894 = true := by
  decide +kernel
def t215893 : CertTree := (.conflictDup 0 3 4 7)
theorem t215893_ok : checkTreeNode 11 72 14 [5,1,13,10,2,9,8,0,3,4] [] [] t215893 = true := by
  decide +kernel
def t215892 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215892_ok : checkTreeNode 11 72 14 [5,1,0,10,2,9,8,0,3,4] [13] [] t215892 = true := by
  decide +kernel
def t215891 : CertTree := (.advance 4 6 t224113)
theorem t215891_ok : checkTreeNode 11 72 14 [5,1,0,9,2,12,8,10,3,4] [] [] t215891 = true := by
  dsimp only [t215891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224113_ok]
  decide +kernel
def t215890 : CertTree := (.conflictDup 4 7 7 10)
theorem t215890_ok : checkTreeNode 11 72 14 [5,1,0,9,2,10,8,13,3,4] [] [] t215890 = true := by
  decide +kernel
def t215889 : CertTree := (.advance 1 3 t224112)
theorem t215889_ok : checkTreeNode 11 72 14 [5,1,13,9,2,10,8,0,3,4] [] [] t215889 = true := by
  dsimp only [t215889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224112_ok]
  decide +kernel
def t215888 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215888_ok : checkTreeNode 11 72 14 [5,1,0,9,2,10,8,0,3,4] [13] [] t215888 = true := by
  decide +kernel
def t215887 : CertTree := (.conflictDup 3 6 6 9)
theorem t215887_ok : checkTreeNode 11 72 14 [5,1,0,13,2,8,11,9,3,4] [] [] t215887 = true := by
  decide +kernel
def t215886 : CertTree := (.conflictDup 0 3 5 7)
theorem t215886_ok : checkTreeNode 11 72 14 [5,1,13,0,2,8,11,9,3,4] [] [] t215886 = true := by
  decide +kernel
def t215885 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t215885_ok : checkTreeNode 11 72 14 [5,1,0,0,2,8,11,9,3,4] [13] [] t215885 = true := by
  decide +kernel
def t215884 : CertTree := (.conflictDup 5 7 7 10)
theorem t215884_ok : checkTreeNode 11 72 14 [5,1,0,9,2,8,12,13,3,4] [] [] t215884 = true := by
  decide +kernel
def t215883 : CertTree := (.conflictDup 2 4 4 7)
theorem t215883_ok : checkTreeNode 11 72 14 [5,1,13,9,2,8,12,0,3,4] [] [] t215883 = true := by
  decide +kernel
def t215882 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t215882_ok : checkTreeNode 11 72 14 [5,1,0,9,2,8,12,0,3,4] [13] [] t215882 = true := by
  decide +kernel
def t215881 : CertTree := (.conflictDup 3 6 6 9)
theorem t215881_ok : checkTreeNode 11 72 14 [5,1,0,8,2,13,11,9,3,4] [] [] t215881 = true := by
  decide +kernel
def t215880 : CertTree := (.conflictDup 0 4 6 10)
theorem t215880_ok : checkTreeNode 11 72 14 [5,1,13,8,2,0,11,9,3,4] [] [] t215880 = true := by
  decide +kernel
def t215879 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215879_ok : checkTreeNode 11 72 14 [5,1,0,8,2,0,11,9,3,4] [13] [] t215879 = true := by
  decide +kernel
def t215878 : CertTree := (.branch false t224110 [(2,t224111)])
theorem t215878_ok : checkTreeNode 11 72 14 [5,1,0,8,2,9,12,13,3,4] [] [] t215878 = true := by
  dsimp only [t215878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224110_ok,t224111_ok]
  decide +kernel
def t215877 : CertTree := (.conflictDup 2 4 5 7)
theorem t215877_ok : checkTreeNode 11 72 14 [5,1,13,8,2,9,12,0,3,4] [] [] t215877 = true := by
  decide +kernel
def t215876 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t215876_ok : checkTreeNode 11 72 14 [5,1,0,8,2,9,12,0,3,4] [13] [] t215876 = true := by
  decide +kernel
def t199399 : CertTree := (.conflictDup 5 7 7 10)
theorem t199399_ok : checkTreeNode 11 72 13 [6,1,4,0,2,12,9,8,10,3] [] [] t199399 = true := by
  decide +kernel
def t199398 : CertTree := (.conflictDup 2 5 7 9)
theorem t199398_ok : checkTreeNode 11 72 13 [6,1,4,12,2,0,9,8,10,3] [] [] t199398 = true := by
  decide +kernel
def t199397 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199397_ok : checkTreeNode 11 72 13 [6,1,4,0,2,0,9,8,10,3] [12] [] t199397 = true := by
  decide +kernel
def t199396 : CertTree := (.conflictDup 4 7 7 10)
theorem t199396_ok : checkTreeNode 11 72 13 [6,1,4,0,2,12,8,9,10,3] [] [] t199396 = true := by
  decide +kernel
def t199395 : CertTree := (.conflictDup 1 5 7 9)
theorem t199395_ok : checkTreeNode 11 72 13 [6,1,4,12,2,0,8,9,10,3] [] [] t199395 = true := by
  decide +kernel
def t199394 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199394_ok : checkTreeNode 11 72 13 [6,1,4,0,2,0,8,9,10,3] [12] [] t199394 = true := by
  decide +kernel
def t199299 : CertTree := (.branch false t215898 [(2,t215899),(3,t215900)])
theorem t199299_ok : checkTreeNode 11 72 13 [5,1,0,0,2,10,9,8,3,4] [] [] t199299 = true := by
  dsimp only [t199299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215898_ok,t215899_ok,t215900_ok]
  decide +kernel
def t199298 : CertTree := (.branch false t215895 [(2,t215896),(5,t215897)])
theorem t199298_ok : checkTreeNode 11 72 13 [5,1,0,10,2,0,9,8,3,4] [] [] t199298 = true := by
  dsimp only [t199298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215895_ok,t215896_ok,t215897_ok]
  decide +kernel
def t199297 : CertTree := (.branch false t215892 [(2,t215893),(7,t215894)])
theorem t199297_ok : checkTreeNode 11 72 13 [5,1,0,10,2,9,8,0,3,4] [] [] t199297 = true := by
  dsimp only [t199297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215892_ok,t215893_ok,t215894_ok]
  decide +kernel
def t199296 : CertTree := (.advance 7 9 t215891)
theorem t199296_ok : checkTreeNode 11 72 13 [5,1,0,9,2,12,8,10,3,4] [] [] t199296 = true := by
  dsimp only [t199296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215891_ok]
  decide +kernel
def t199295 : CertTree := (.conflictDup 1 3 7 9)
theorem t199295_ok : checkTreeNode 11 72 13 [5,1,12,9,2,0,8,10,3,4] [] [] t199295 = true := by
  decide +kernel
def t199294 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199294_ok : checkTreeNode 11 72 13 [5,1,0,9,2,0,8,10,3,4] [12] [] t199294 = true := by
  decide +kernel
def t199293 : CertTree := (.branch false t215888 [(2,t215889),(7,t215890)])
theorem t199293_ok : checkTreeNode 11 72 13 [5,1,0,9,2,10,8,0,3,4] [] [] t199293 = true := by
  dsimp only [t199293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215888_ok,t215889_ok,t215890_ok]
  decide +kernel
def t199292 : CertTree := (.conflictDup 4 6 7 9)
theorem t199292_ok : checkTreeNode 11 72 13 [5,1,9,0,2,12,8,11,3,4] [] [] t199292 = true := by
  decide +kernel
def t199291 : CertTree := (.conflictDup 3 5 7 9)
theorem t199291_ok : checkTreeNode 11 72 13 [5,1,9,12,2,0,8,11,3,4] [] [] t199291 = true := by
  decide +kernel
def t199290 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199290_ok : checkTreeNode 11 72 13 [5,1,9,0,2,0,8,11,3,4] [12] [] t199290 = true := by
  decide +kernel
def t199289 : CertTree := (.conflictDup 5 7 7 10)
theorem t199289_ok : checkTreeNode 11 72 13 [5,1,9,0,2,11,8,12,3,4] [] [] t199289 = true := by
  decide +kernel
def t199288 : CertTree := (.conflictDup 2 4 4 7)
theorem t199288_ok : checkTreeNode 11 72 13 [5,1,9,12,2,11,8,0,3,4] [] [] t199288 = true := by
  decide +kernel
def t199287 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199287_ok : checkTreeNode 11 72 13 [5,1,9,0,2,11,8,0,3,4] [12] [] t199287 = true := by
  decide +kernel
def t199286 : CertTree := (.conflictDup 0 3 7 9)
theorem t199286_ok : checkTreeNode 11 72 13 [5,1,9,11,2,0,8,12,3,4] [] [] t199286 = true := by
  decide +kernel
def t199285 : CertTree := (.conflictDup 2 4 5 7)
theorem t199285_ok : checkTreeNode 11 72 13 [5,1,9,11,2,12,8,0,3,4] [] [] t199285 = true := by
  decide +kernel
def t199284 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t199284_ok : checkTreeNode 11 72 13 [5,1,9,11,2,0,8,0,3,4] [12] [] t199284 = true := by
  decide +kernel
def t199283 : CertTree := (.branch false t215885 [(2,t215886),(3,t215887)])
theorem t199283_ok : checkTreeNode 11 72 13 [5,1,0,0,2,8,11,9,3,4] [] [] t199283 = true := by
  dsimp only [t199283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215885_ok,t215886_ok,t215887_ok]
  decide +kernel
def t199282 : CertTree := (.conflictDup 3 5 7 9)
theorem t199282_ok : checkTreeNode 11 72 13 [5,1,0,12,2,8,9,11,3,4] [] [] t199282 = true := by
  decide +kernel
def t199281 : CertTree := (.conflictDup 0 3 7 10)
theorem t199281_ok : checkTreeNode 11 72 13 [5,1,12,0,2,8,9,11,3,4] [] [] t199281 = true := by
  decide +kernel
def t199280 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199280_ok : checkTreeNode 11 72 13 [5,1,0,0,2,8,9,11,3,4] [12] [] t199280 = true := by
  decide +kernel
def t199279 : CertTree := (.conflictDup 4 7 7 10)
theorem t199279_ok : checkTreeNode 11 72 13 [5,1,0,11,2,8,9,12,3,4] [] [] t199279 = true := by
  decide +kernel
def t199278 : CertTree := (.conflictDup 1 3 3 5)
theorem t199278_ok : checkTreeNode 11 72 13 [5,1,12,11,2,8,9,0,3,4] [] [] t199278 = true := by
  decide +kernel
def t199277 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199277_ok : checkTreeNode 11 72 13 [5,1,0,11,2,8,9,0,3,4] [12] [] t199277 = true := by
  decide +kernel
def t199276 : CertTree := (.conflictDup 3 6 7 10)
theorem t199276_ok : checkTreeNode 11 72 13 [5,1,0,9,2,8,0,12,3,4] [] [] t199276 = true := by
  decide +kernel
def t199275 : CertTree := (.branch false t215882 [(2,t215883),(7,t215884)])
theorem t199275_ok : checkTreeNode 11 72 13 [5,1,0,9,2,8,12,0,3,4] [] [] t199275 = true := by
  dsimp only [t199275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215882_ok,t215883_ok,t215884_ok]
  decide +kernel
def t199274 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t199274_ok : checkTreeNode 11 72 13 [5,1,12,9,2,8,0,0,3,4] [] [] t199274 = true := by
  decide +kernel
def t199273 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199273_ok : checkTreeNode 11 72 13 [5,1,0,9,2,8,0,0,3,4] [12] [] t199273 = true := by
  decide +kernel
def t199272 : CertTree := (.branch false t215879 [(2,t215880),(5,t215881)])
theorem t199272_ok : checkTreeNode 11 72 13 [5,1,0,8,2,0,11,9,3,4] [] [] t199272 = true := by
  dsimp only [t199272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215879_ok,t215880_ok,t215881_ok]
  decide +kernel
def t199271 : CertTree := (.conflictDup 4 6 7 9)
theorem t199271_ok : checkTreeNode 11 72 13 [5,1,0,8,2,12,9,11,3,4] [] [] t199271 = true := by
  decide +kernel
def t199270 : CertTree := (.conflictDup 0 3 7 10)
theorem t199270_ok : checkTreeNode 11 72 13 [5,1,12,8,2,0,9,11,3,4] [] [] t199270 = true := by
  decide +kernel
def t199269 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199269_ok : checkTreeNode 11 72 13 [5,1,0,8,2,0,9,11,3,4] [12] [] t199269 = true := by
  decide +kernel
def t199268 : CertTree := (.conflictDup 3 6 6 8)
theorem t199268_ok : checkTreeNode 11 72 13 [5,1,0,8,2,11,9,12,3,4] [] [] t199268 = true := by
  decide +kernel
def t199267 : CertTree := (.conflictDup 2 4 5 7)
theorem t199267_ok : checkTreeNode 11 72 13 [5,1,12,8,2,11,9,0,3,4] [] [] t199267 = true := by
  decide +kernel
def t199266 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199266_ok : checkTreeNode 11 72 13 [5,1,0,8,2,11,9,0,3,4] [12] [] t199266 = true := by
  decide +kernel
def t199265 : CertTree := (.conflictDup 3 6 7 10)
theorem t199265_ok : checkTreeNode 11 72 13 [5,1,0,8,2,9,0,12,3,4] [] [] t199265 = true := by
  decide +kernel
def t199264 : CertTree := (.branch false t215876 [(2,t215877),(7,t215878)])
theorem t199264_ok : checkTreeNode 11 72 13 [5,1,0,8,2,9,12,0,3,4] [] [] t199264 = true := by
  dsimp only [t199264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215876_ok,t215877_ok,t215878_ok]
  decide +kernel
def t199263 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t199263_ok : checkTreeNode 11 72 13 [5,1,12,8,2,9,0,0,3,4] [] [] t199263 = true := by
  decide +kernel
def t199262 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199262_ok : checkTreeNode 11 72 13 [5,1,0,8,2,9,0,0,3,4] [12] [] t199262 = true := by
  decide +kernel
def t172159 : CertTree := (.branch false t199397 [(3,t199398),(5,t199399)])
theorem t172159_ok : checkTreeNode 11 72 12 [6,1,4,0,2,0,9,8,10,3] [] [] t172159 = true := by
  dsimp only [t172159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199397_ok,t199398_ok,t199399_ok]
  decide +kernel
def t172158 : CertTree := (.branch false t199394 [(3,t199395),(5,t199396)])
theorem t172158_ok : checkTreeNode 11 72 12 [6,1,4,0,2,0,8,9,10,3] [] [] t172158 = true := by
  dsimp only [t172158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199394_ok,t199395_ok,t199396_ok]
  decide +kernel
def t172018 : CertTree := (.advance 4 6 t199299)
theorem t172018_ok : checkTreeNode 11 72 12 [5,1,0,0,2,10,9,8,3,4] [] [] t172018 = true := by
  dsimp only [t172018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199299_ok]
  decide +kernel
def t172017 : CertTree := (.advance 3 5 t199298)
theorem t172017_ok : checkTreeNode 11 72 12 [5,1,0,10,2,0,9,8,3,4] [] [] t172017 = true := by
  dsimp only [t172017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199298_ok]
  decide +kernel
def t172016 : CertTree := (.advance 3 5 t199297)
theorem t172016_ok : checkTreeNode 11 72 12 [5,1,0,10,2,9,8,0,3,4] [] [] t172016 = true := by
  dsimp only [t172016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199297_ok]
  decide +kernel
def t172015 : CertTree := (.branch false t199294 [(2,t199295),(5,t199296)])
theorem t172015_ok : checkTreeNode 11 72 12 [5,1,0,9,2,0,8,10,3,4] [] [] t172015 = true := by
  dsimp only [t172015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199294_ok,t199295_ok,t199296_ok]
  decide +kernel
def t172014 : CertTree := (.advance 4 6 t199293)
theorem t172014_ok : checkTreeNode 11 72 12 [5,1,0,9,2,10,8,0,3,4] [] [] t172014 = true := by
  dsimp only [t172014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199293_ok]
  decide +kernel
def t172013 : CertTree := (.branch false t199290 [(3,t199291),(5,t199292)])
theorem t172013_ok : checkTreeNode 11 72 12 [5,1,9,0,2,0,8,11,3,4] [] [] t172013 = true := by
  dsimp only [t172013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199290_ok,t199291_ok,t199292_ok]
  decide +kernel
def t172012 : CertTree := (.branch false t199287 [(3,t199288),(7,t199289)])
theorem t172012_ok : checkTreeNode 11 72 12 [5,1,9,0,2,11,8,0,3,4] [] [] t172012 = true := by
  dsimp only [t172012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199287_ok,t199288_ok,t199289_ok]
  decide +kernel
def t172011 : CertTree := (.branch false t199284 [(5,t199285),(7,t199286)])
theorem t172011_ok : checkTreeNode 11 72 12 [5,1,9,11,2,0,8,0,3,4] [] [] t172011 = true := by
  dsimp only [t172011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199284_ok,t199285_ok,t199286_ok]
  decide +kernel
def t172010 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t172010_ok : checkTreeNode 11 72 12 [5,1,9,0,2,0,8,0,3,4] [11] [] t172010 = true := by
  decide +kernel
def t172009 : CertTree := (.advance 7 9 t199283)
theorem t172009_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,11,9,3,4] [] [] t172009 = true := by
  dsimp only [t172009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199283_ok]
  decide +kernel
def t172008 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t172008_ok : checkTreeNode 11 72 12 [5,1,0,11,2,8,0,9,3,4] [] [] t172008 = true := by
  decide +kernel
def t172007 : CertTree := (.conflictDup 1 3 7 9)
theorem t172007_ok : checkTreeNode 11 72 12 [5,1,11,0,2,8,0,9,3,4] [] [] t172007 = true := by
  decide +kernel
def t172006 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172006_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,0,9,3,4] [11] [] t172006 = true := by
  decide +kernel
def t172005 : CertTree := (.branch false t199280 [(2,t199281),(3,t199282)])
theorem t172005_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,9,11,3,4] [] [] t172005 = true := by
  dsimp only [t172005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199280_ok,t199281_ok,t199282_ok]
  decide +kernel
def t172004 : CertTree := (.branch false t199277 [(2,t199278),(7,t199279)])
theorem t172004_ok : checkTreeNode 11 72 12 [5,1,0,11,2,8,9,0,3,4] [] [] t172004 = true := by
  dsimp only [t172004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199277_ok,t199278_ok,t199279_ok]
  decide +kernel
def t172003 : CertTree := (.conflictDup 0 3 5 7)
theorem t172003_ok : checkTreeNode 11 72 12 [5,1,11,0,2,8,9,0,3,4] [] [] t172003 = true := by
  decide +kernel
def t172002 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t172002_ok : checkTreeNode 11 72 12 [5,1,0,0,2,8,9,0,3,4] [11] [] t172002 = true := by
  decide +kernel
def t172001 : CertTree := (.branch false t199273 [(2,t199274),(6,t199275),(7,t199276)])
theorem t172001_ok : checkTreeNode 11 72 12 [5,1,0,9,2,8,0,0,3,4] [] [] t172001 = true := by
  dsimp only [t172001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199273_ok,t199274_ok,t199275_ok,t199276_ok]
  decide +kernel
def t172000 : CertTree := (.advance 7 9 t199272)
theorem t172000_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,11,9,3,4] [] [] t172000 = true := by
  dsimp only [t172000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199272_ok]
  decide +kernel
def t171999 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t171999_ok : checkTreeNode 11 72 12 [5,1,0,8,2,11,0,9,3,4] [] [] t171999 = true := by
  decide +kernel
def t171998 : CertTree := (.conflictDup 1 3 7 9)
theorem t171998_ok : checkTreeNode 11 72 12 [5,1,11,8,2,0,0,9,3,4] [] [] t171998 = true := by
  decide +kernel
def t171997 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171997_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,0,9,3,4] [11] [] t171997 = true := by
  decide +kernel
def t171996 : CertTree := (.branch false t199269 [(2,t199270),(5,t199271)])
theorem t171996_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,9,11,3,4] [] [] t171996 = true := by
  dsimp only [t171996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199269_ok,t199270_ok,t199271_ok]
  decide +kernel
def t171995 : CertTree := (.branch false t199266 [(2,t199267),(7,t199268)])
theorem t171995_ok : checkTreeNode 11 72 12 [5,1,0,8,2,11,9,0,3,4] [] [] t171995 = true := by
  dsimp only [t171995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199266_ok,t199267_ok,t199268_ok]
  decide +kernel
def t171994 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t171994_ok : checkTreeNode 11 72 12 [5,1,11,8,2,0,9,0,3,4] [] [] t171994 = true := by
  decide +kernel
def t171993 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t171993_ok : checkTreeNode 11 72 12 [5,1,0,8,2,0,9,0,3,4] [11] [] t171993 = true := by
  decide +kernel
def t171992 : CertTree := (.branch false t199262 [(2,t199263),(6,t199264),(7,t199265)])
theorem t171992_ok : checkTreeNode 11 72 12 [5,1,0,8,2,9,0,0,3,4] [] [] t171992 = true := by
  dsimp only [t171992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199262_ok,t199263_ok,t199264_ok,t199265_ok]
  decide +kernel
def t136871 : CertTree := (.advance 0 3 t172159)
theorem t136871_ok : checkTreeNode 11 72 11 [6,1,4,0,2,0,9,8,10,3] [] [] t136871 = true := by
  dsimp only [t136871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172159_ok]
  decide +kernel
def t136870 : CertTree := (.dual 9 [(1,p 0xa94940a49c68a41852082902),(3,p 0x4a52)] [])
theorem t136870_ok : checkTreeNode 11 72 11 [6,1,4,0,2,10,9,8,0,3] [] [] t136870 = true := by
  decide +kernel
def t136869 : CertTree := (.conflictDup 1 5 6 8)
theorem t136869_ok : checkTreeNode 11 72 11 [6,1,4,10,2,0,9,8,0,3] [] [] t136869 = true := by
  decide +kernel
def t136868 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136868_ok : checkTreeNode 11 72 11 [6,1,4,0,2,0,9,8,0,3] [10] [] t136868 = true := by
  decide +kernel
def t136867 : CertTree := (.advance 0 3 t172158)
theorem t136867_ok : checkTreeNode 11 72 11 [6,1,4,0,2,0,8,9,10,3] [] [] t136867 = true := by
  dsimp only [t136867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172158_ok]
  decide +kernel
def t136866 : CertTree := (.dual 9 [(1,p 0xa94940a49c68a41852082902),(3,p 0x4a52)] [])
theorem t136866_ok : checkTreeNode 11 72 11 [6,1,4,0,2,10,8,9,0,3] [] [] t136866 = true := by
  decide +kernel
def t136865 : CertTree := (.conflictDup 1 5 6 8)
theorem t136865_ok : checkTreeNode 11 72 11 [6,1,4,10,2,0,8,9,0,3] [] [] t136865 = true := by
  decide +kernel
def t136864 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136864_ok : checkTreeNode 11 72 11 [6,1,4,0,2,0,8,9,0,3] [10] [] t136864 = true := by
  decide +kernel
def t136725 : CertTree := (.advance 7 9 t172018)
theorem t136725_ok : checkTreeNode 11 72 11 [5,1,0,0,2,10,9,8,3,4] [] [] t136725 = true := by
  dsimp only [t136725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172018_ok]
  decide +kernel
def t136724 : CertTree := (.advance 7 9 t172017)
theorem t136724_ok : checkTreeNode 11 72 11 [5,1,0,10,2,0,9,8,3,4] [] [] t136724 = true := by
  dsimp only [t136724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172017_ok]
  decide +kernel
def t136723 : CertTree := (.conflictDup 1 3 7 9)
theorem t136723_ok : checkTreeNode 11 72 11 [5,1,10,0,2,0,9,8,3,4] [] [] t136723 = true := by
  decide +kernel
def t136722 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136722_ok : checkTreeNode 11 72 11 [5,1,0,0,2,0,9,8,3,4] [10] [] t136722 = true := by
  decide +kernel
def t136721 : CertTree := (.conflictDup 4 6 7 9)
theorem t136721_ok : checkTreeNode 11 72 11 [5,1,0,0,2,10,8,9,3,4] [] [] t136721 = true := by
  decide +kernel
def t136720 : CertTree := (.conflictDup 3 5 7 9)
theorem t136720_ok : checkTreeNode 11 72 11 [5,1,0,10,2,0,8,9,3,4] [] [] t136720 = true := by
  decide +kernel
def t136719 : CertTree := (.conflictDup 0 3 7 10)
theorem t136719_ok : checkTreeNode 11 72 11 [5,1,10,0,2,0,8,9,3,4] [] [] t136719 = true := by
  decide +kernel
def t136718 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136718_ok : checkTreeNode 11 72 11 [5,1,0,0,2,0,8,9,3,4] [10] [] t136718 = true := by
  decide +kernel
def t136717 : CertTree := (.conflictDup 5 7 7 10)
theorem t136717_ok : checkTreeNode 11 72 11 [5,1,0,0,2,9,8,10,3,4] [] [] t136717 = true := by
  decide +kernel
def t136716 : CertTree := (.advance 4 6 t172016)
theorem t136716_ok : checkTreeNode 11 72 11 [5,1,0,10,2,9,8,0,3,4] [] [] t136716 = true := by
  dsimp only [t136716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172016_ok]
  decide +kernel
def t136715 : CertTree := (.conflictDup 1 3 4 6)
theorem t136715_ok : checkTreeNode 11 72 11 [5,1,10,0,2,9,8,0,3,4] [] [] t136715 = true := by
  decide +kernel
def t136714 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136714_ok : checkTreeNode 11 72 11 [5,1,0,0,2,9,8,0,3,4] [10] [] t136714 = true := by
  decide +kernel
def t136713 : CertTree := (.advance 3 5 t172015)
theorem t136713_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,8,10,3,4] [] [] t136713 = true := by
  dsimp only [t136713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172015_ok]
  decide +kernel
def t136712 : CertTree := (.advance 3 5 t172014)
theorem t136712_ok : checkTreeNode 11 72 11 [5,1,0,9,2,10,8,0,3,4] [] [] t136712 = true := by
  dsimp only [t136712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172014_ok]
  decide +kernel
def t136711 : CertTree := (.conflictDup 1 3 3 5)
theorem t136711_ok : checkTreeNode 11 72 11 [5,1,10,9,2,0,8,0,3,4] [] [] t136711 = true := by
  decide +kernel
def t136710 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136710_ok : checkTreeNode 11 72 11 [5,1,0,9,2,0,8,0,3,4] [10] [] t136710 = true := by
  decide +kernel
def t136709 : CertTree := (.branch false t172010 [(3,t172011),(5,t172012),(7,t172013)])
theorem t136709_ok : checkTreeNode 11 72 11 [5,1,9,0,2,0,8,0,3,4] [] [] t136709 = true := by
  dsimp only [t136709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172010_ok,t172011_ok,t172012_ok,t172013_ok]
  decide +kernel
def t136708 : CertTree := (.branch false t172006 [(2,t172007),(3,t172008),(6,t172009)])
theorem t136708_ok : checkTreeNode 11 72 11 [5,1,0,0,2,8,0,9,3,4] [] [] t136708 = true := by
  dsimp only [t136708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172006_ok,t172007_ok,t172008_ok,t172009_ok]
  decide +kernel
def t136707 : CertTree := (.branch false t172002 [(2,t172003),(3,t172004),(7,t172005)])
theorem t136707_ok : checkTreeNode 11 72 11 [5,1,0,0,2,8,9,0,3,4] [] [] t136707 = true := by
  dsimp only [t136707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172002_ok,t172003_ok,t172004_ok,t172005_ok]
  decide +kernel
def t136706 : CertTree := (.advance 3 5 t172001)
theorem t136706_ok : checkTreeNode 11 72 11 [5,1,0,9,2,8,0,0,3,4] [] [] t136706 = true := by
  dsimp only [t136706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172001_ok]
  decide +kernel
def t136705 : CertTree := (.branch false t171997 [(2,t171998),(5,t171999),(6,t172000)])
theorem t136705_ok : checkTreeNode 11 72 11 [5,1,0,8,2,0,0,9,3,4] [] [] t136705 = true := by
  dsimp only [t136705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171997_ok,t171998_ok,t171999_ok,t172000_ok]
  decide +kernel
def t136704 : CertTree := (.branch false t171993 [(2,t171994),(5,t171995),(7,t171996)])
theorem t136704_ok : checkTreeNode 11 72 11 [5,1,0,8,2,0,9,0,3,4] [] [] t136704 = true := by
  dsimp only [t136704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171993_ok,t171994_ok,t171995_ok,t171996_ok]
  decide +kernel
def t136703 : CertTree := (.advance 4 6 t171992)
theorem t136703_ok : checkTreeNode 11 72 11 [5,1,0,8,2,9,0,0,3,4] [] [] t136703 = true := by
  dsimp only [t136703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171992_ok]
  decide +kernel
def t97961 : CertTree := (.conflictDup 0 3 8 10)
theorem t97961_ok : checkTreeNode 11 72 10 [7,1,4,0,2,0,0,6,9,3] [] [] t97961 = true := by
  decide +kernel
def t97960 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x29291a318a)] [])
theorem t97960_ok : checkTreeNode 11 72 10 [7,1,4,0,2,0,9,6,0,3] [] [] t97960 = true := by
  decide +kernel
def t97959 : CertTree := (.dual 10000 [(909,p 0x54a4a0a90730839468c41862082902),(2273,p 0xa4a439ce)] [])
theorem t97959_ok : checkTreeNode 11 72 10 [7,1,4,0,2,9,0,6,0,3] [] [] t97959 = true := by
  decide +kernel
def t97958 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t97958_ok : checkTreeNode 11 72 10 [7,1,4,9,2,0,0,6,0,3] [] [] t97958 = true := by
  decide +kernel
def t97957 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97957_ok : checkTreeNode 11 72 10 [7,1,4,0,2,0,0,6,0,3] [9] [] t97957 = true := by
  decide +kernel
def t97956 : CertTree := (.conflictDup 0 3 8 10)
theorem t97956_ok : checkTreeNode 11 72 10 [7,1,4,0,2,0,6,0,9,3] [] [] t97956 = true := by
  decide +kernel
def t97955 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x29291a318a)] [])
theorem t97955_ok : checkTreeNode 11 72 10 [7,1,4,0,2,0,6,9,0,3] [] [] t97955 = true := by
  decide +kernel
def t97954 : CertTree := (.dual 9999 [(833,p 0x555290712830841478c41862082902),(2084,p 0x2a4210)] [])
theorem t97954_ok : checkTreeNode 11 72 10 [7,1,4,0,2,9,6,0,0,3] [] [] t97954 = true := by
  decide +kernel
def t97953 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t97953_ok : checkTreeNode 11 72 10 [7,1,4,9,2,0,6,0,0,3] [] [] t97953 = true := by
  decide +kernel
def t97952 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97952_ok : checkTreeNode 11 72 10 [7,1,4,0,2,0,6,0,0,3] [9] [] t97952 = true := by
  decide +kernel
def t97951 : CertTree := (.dual 10002 [(1667,p 0x89e398a2c520c2904),(1666,p 0x79a318a)] [])
theorem t97951_ok : checkTreeNode 11 72 10 [6,1,4,0,2,0,0,8,9,3] [] [] t97951 = true := by
  decide +kernel
def t97950 : CertTree := (.branch false t136868 [(3,t136869),(5,t136870),(8,t136871)])
theorem t97950_ok : checkTreeNode 11 72 10 [6,1,4,0,2,0,9,8,0,3] [] [] t97950 = true := by
  dsimp only [t97950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136868_ok,t136869_ok,t136870_ok,t136871_ok]
  decide +kernel
def t97949 : CertTree := (.conflictDup 0 3 4 6)
theorem t97949_ok : checkTreeNode 11 72 10 [6,1,4,0,2,9,0,8,0,3] [] [] t97949 = true := by
  decide +kernel
def t97948 : CertTree := (.conflictDup 0 3 3 5)
theorem t97948_ok : checkTreeNode 11 72 10 [6,1,4,9,2,0,0,8,0,3] [] [] t97948 = true := by
  decide +kernel
def t97947 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97947_ok : checkTreeNode 11 72 10 [6,1,4,0,2,0,0,8,0,3] [9] [] t97947 = true := by
  decide +kernel
def t97946 : CertTree := (.dual 10003 [(1429,p 0x2a420e3c731458a41852082102),(4285,p 0x8420318c)] [])
theorem t97946_ok : checkTreeNode 11 72 10 [6,1,4,0,2,0,8,0,9,3] [] [] t97946 = true := by
  decide +kernel
def t97945 : CertTree := (.branch false t136864 [(3,t136865),(5,t136866),(8,t136867)])
theorem t97945_ok : checkTreeNode 11 72 10 [6,1,4,0,2,0,8,9,0,3] [] [] t97945 = true := by
  dsimp only [t97945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136864_ok,t136865_ok,t136866_ok,t136867_ok]
  decide +kernel
def t97944 : CertTree := (.conflictDup 0 3 4 6)
theorem t97944_ok : checkTreeNode 11 72 10 [6,1,4,0,2,9,8,0,0,3] [] [] t97944 = true := by
  decide +kernel
def t97943 : CertTree := (.conflictDup 0 3 3 5)
theorem t97943_ok : checkTreeNode 11 72 10 [6,1,4,9,2,0,8,0,0,3] [] [] t97943 = true := by
  decide +kernel
def t97942 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97942_ok : checkTreeNode 11 72 10 [6,1,4,0,2,0,8,0,0,3] [9] [] t97942 = true := by
  decide +kernel
def t97841 : CertTree := (.branch false t136722 [(2,t136723),(3,t136724),(5,t136725)])
theorem t97841_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,9,8,3,4] [] [] t97841 = true := by
  dsimp only [t97841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136722_ok,t136723_ok,t136724_ok,t136725_ok]
  decide +kernel
def t97840 : CertTree := (.conflictDup 4 6 7 9)
theorem t97840_ok : checkTreeNode 11 72 10 [5,1,0,0,2,9,0,8,3,4] [] [] t97840 = true := by
  decide +kernel
def t97839 : CertTree := (.conflictDup 3 5 7 9)
theorem t97839_ok : checkTreeNode 11 72 10 [5,1,0,9,2,0,0,8,3,4] [] [] t97839 = true := by
  decide +kernel
def t97838 : CertTree := (.conflictDup 0 3 7 10)
theorem t97838_ok : checkTreeNode 11 72 10 [5,1,9,0,2,0,0,8,3,4] [] [] t97838 = true := by
  decide +kernel
def t97837 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t97837_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,0,8,3,4] [9] [] t97837 = true := by
  decide +kernel
def t97836 : CertTree := (.branch false t136718 [(2,t136719),(3,t136720),(5,t136721)])
theorem t97836_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,8,9,3,4] [] [] t97836 = true := by
  dsimp only [t97836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136718_ok,t136719_ok,t136720_ok,t136721_ok]
  decide +kernel
def t97835 : CertTree := (.branch false t136714 [(2,t136715),(3,t136716),(7,t136717)])
theorem t97835_ok : checkTreeNode 11 72 10 [5,1,0,0,2,9,8,0,3,4] [] [] t97835 = true := by
  dsimp only [t97835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136714_ok,t136715_ok,t136716_ok,t136717_ok]
  decide +kernel
def t97834 : CertTree := (.branch false t136710 [(2,t136711),(5,t136712),(7,t136713)])
theorem t97834_ok : checkTreeNode 11 72 10 [5,1,0,9,2,0,8,0,3,4] [] [] t97834 = true := by
  dsimp only [t97834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136710_ok,t136711_ok,t136712_ok,t136713_ok]
  decide +kernel
def t97833 : CertTree := (.advance 1 3 t136709)
theorem t97833_ok : checkTreeNode 11 72 10 [5,1,9,0,2,0,8,0,3,4] [] [] t97833 = true := by
  dsimp only [t97833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136709_ok]
  decide +kernel
def t97832 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97832_ok : checkTreeNode 11 72 10 [5,1,0,0,2,0,8,0,3,4] [9] [] t97832 = true := by
  decide +kernel
def t97831 : CertTree := (.advance 4 6 t136708)
theorem t97831_ok : checkTreeNode 11 72 10 [5,1,0,0,2,8,0,9,3,4] [] [] t97831 = true := by
  dsimp only [t97831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136708_ok]
  decide +kernel
def t97830 : CertTree := (.advance 4 6 t136707)
theorem t97830_ok : checkTreeNode 11 72 10 [5,1,0,0,2,8,9,0,3,4] [] [] t97830 = true := by
  dsimp only [t97830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136707_ok]
  decide +kernel
def t97829 : CertTree := (.advance 4 6 t136706)
theorem t97829_ok : checkTreeNode 11 72 10 [5,1,0,9,2,8,0,0,3,4] [] [] t97829 = true := by
  dsimp only [t97829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136706_ok]
  decide +kernel
def t97828 : CertTree := (.conflictDup 1 3 4 6)
theorem t97828_ok : checkTreeNode 11 72 10 [5,1,9,0,2,8,0,0,3,4] [] [] t97828 = true := by
  decide +kernel
def t97827 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97827_ok : checkTreeNode 11 72 10 [5,1,0,0,2,8,0,0,3,4] [9] [] t97827 = true := by
  decide +kernel
def t97826 : CertTree := (.advance 3 5 t136705)
theorem t97826_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,0,9,3,4] [] [] t97826 = true := by
  dsimp only [t97826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136705_ok]
  decide +kernel
def t97825 : CertTree := (.advance 3 5 t136704)
theorem t97825_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,9,0,3,4] [] [] t97825 = true := by
  dsimp only [t97825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136704_ok]
  decide +kernel
def t97824 : CertTree := (.advance 3 5 t136703)
theorem t97824_ok : checkTreeNode 11 72 10 [5,1,0,8,2,9,0,0,3,4] [] [] t97824 = true := by
  dsimp only [t97824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136703_ok]
  decide +kernel
def t97823 : CertTree := (.conflictDup 1 3 3 5)
theorem t97823_ok : checkTreeNode 11 72 10 [5,1,9,8,2,0,0,0,3,4] [] [] t97823 = true := by
  decide +kernel
def t97822 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97822_ok : checkTreeNode 11 72 10 [5,1,0,8,2,0,0,0,3,4] [9] [] t97822 = true := by
  decide +kernel
def t60094 : CertTree := (.branch false t97957 [(3,t97958),(5,t97959),(6,t97960),(8,t97961)])
theorem t60094_ok : checkTreeNode 11 72 9 [7,1,4,0,2,0,0,6,0,3] [] [] t60094 = true := by
  dsimp only [t60094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97957_ok,t97958_ok,t97959_ok,t97960_ok,t97961_ok]
  decide +kernel
def t60093 : CertTree := (.branch false t97952 [(3,t97953),(5,t97954),(7,t97955),(8,t97956)])
theorem t60093_ok : checkTreeNode 11 72 9 [7,1,4,0,2,0,6,0,0,3] [] [] t60093 = true := by
  dsimp only [t60093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97952_ok,t97953_ok,t97954_ok,t97955_ok,t97956_ok]
  decide +kernel
def t60092 : CertTree := (.conflictDup 0 3 8 10)
theorem t60092_ok : checkTreeNode 11 72 9 [6,1,4,0,2,0,0,0,8,3] [] [] t60092 = true := by
  decide +kernel
def t60091 : CertTree := (.branch false t97947 [(3,t97948),(5,t97949),(6,t97950),(8,t97951)])
theorem t60091_ok : checkTreeNode 11 72 9 [6,1,4,0,2,0,0,8,0,3] [] [] t60091 = true := by
  dsimp only [t60091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97947_ok,t97948_ok,t97949_ok,t97950_ok,t97951_ok]
  decide +kernel
def t60090 : CertTree := (.branch false t97942 [(3,t97943),(5,t97944),(7,t97945),(8,t97946)])
theorem t60090_ok : checkTreeNode 11 72 9 [6,1,4,0,2,0,8,0,0,3] [] [] t60090 = true := by
  dsimp only [t60090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97942_ok,t97943_ok,t97944_ok,t97945_ok,t97946_ok]
  decide +kernel
def t60089 : CertTree := (.dual 10000 [(588,p 0xaaa990730839468c41862082902),(3530,p 0x1544739c2108),(2353,p 0x2239ce)] [])
theorem t60089_ok : checkTreeNode 11 72 9 [6,1,4,0,2,8,0,0,0,3] [] [] t60089 = true := by
  decide +kernel
def t60088 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t60088_ok : checkTreeNode 11 72 9 [6,1,4,8,2,0,0,0,0,3] [] [] t60088 = true := by
  decide +kernel
def t60087 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t60087_ok : checkTreeNode 11 72 9 [6,1,4,0,2,0,0,0,0,3] [8] [] t60087 = true := by
  decide +kernel
def t60021 : CertTree := (.branch false t97837 [(2,t97838),(3,t97839),(5,t97840),(6,t97841)])
theorem t60021_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,0,8,3,4] [] [] t60021 = true := by
  dsimp only [t60021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97837_ok,t97838_ok,t97839_ok,t97840_ok,t97841_ok]
  decide +kernel
def t60020 : CertTree := (.branch false t97832 [(2,t97833),(3,t97834),(5,t97835),(7,t97836)])
theorem t60020_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,8,0,3,4] [] [] t60020 = true := by
  dsimp only [t60020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97832_ok,t97833_ok,t97834_ok,t97835_ok,t97836_ok]
  decide +kernel
def t60019 : CertTree := (.branch false t97827 [(2,t97828),(3,t97829),(6,t97830),(7,t97831)])
theorem t60019_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,0,0,3,4] [] [] t60019 = true := by
  dsimp only [t60019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97827_ok,t97828_ok,t97829_ok,t97830_ok,t97831_ok]
  decide +kernel
def t60018 : CertTree := (.branch false t97822 [(2,t97823),(5,t97824),(6,t97825),(7,t97826)])
theorem t60018_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,0,0,3,4] [] [] t60018 = true := by
  dsimp only [t60018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97822_ok,t97823_ok,t97824_ok,t97825_ok,t97826_ok]
  decide +kernel
def t60017 : CertTree := (.dual 2 [(1,p 0x4cf3463142908),(1,p 0x39ce)] [])
theorem t60017_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,0,0,3,4] [] [] t60017 = true := by
  decide +kernel
def t60016 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t60016_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,0,0,3,4] [8] [] t60016 = true := by
  decide +kernel
def t30603 : CertTree := (.dual 10001 [(667,p 0x2a890628d14830a410b),(666,p 0x2678e628b14830a4107),(1334,p 0x1e68c6287),(666,p 0x3)] [])
theorem t30603_ok : checkTreeNode 11 72 8 [0,1,4,0,2,0,0,6,7,3] [] [] t30603 = true := by
  decide +kernel
def t30602 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t30602_ok : checkTreeNode 11 72 8 [0,1,4,0,2,0,7,6,0,3] [] [] t30602 = true := by
  decide +kernel
def t30601 : CertTree := (.dual 10001 [(667,p 0xa94941520e610728d14830a410b),(666,p 0xa9494131ce60e728b14830a4107),(1334,p 0x29290e7387),(666,p 0x3)] [])
theorem t30601_ok : checkTreeNode 11 72 8 [0,1,4,0,2,7,0,6,0,3] [] [] t30601 = true := by
  decide +kernel
def t30600 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t30600_ok : checkTreeNode 11 72 8 [0,1,4,7,2,0,0,6,0,3] [] [] t30600 = true := by
  decide +kernel
def t30599 : CertTree := (.advance 0 2 t60094)
theorem t30599_ok : checkTreeNode 11 72 8 [7,1,4,0,2,0,0,6,0,3] [] [] t30599 = true := by
  dsimp only [t30599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60094_ok]
  decide +kernel
def t30598 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t30598_ok : checkTreeNode 11 72 8 [0,1,4,0,2,0,0,6,0,3] [7] [] t30598 = true := by
  decide +kernel
def t30597 : CertTree := (.dual 10001 [(667,p 0x54a41c890628d14830a410b),(666,p 0x54941c78e628b14830a4107),(1334,p 0x842068c6287),(666,p 0x3)] [])
theorem t30597_ok : checkTreeNode 11 72 8 [0,1,4,0,2,0,6,0,7,3] [] [] t30597 = true := by
  decide +kernel
def t30596 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t30596_ok : checkTreeNode 11 72 8 [0,1,4,0,2,0,6,7,0,3] [] [] t30596 = true := by
  decide +kernel
def t30595 : CertTree := (.dual 10001 [(667,p 0xaaa520e210610828d14830a410b),(666,p 0x2aa92838b14830a4107),(1334,p 0xa908407),(666,p 0x3)] [])
theorem t30595_ok : checkTreeNode 11 72 8 [0,1,4,0,2,7,6,0,0,3] [] [] t30595 = true := by
  decide +kernel
def t30594 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t30594_ok : checkTreeNode 11 72 8 [0,1,4,7,2,0,6,0,0,3] [] [] t30594 = true := by
  decide +kernel
def t30593 : CertTree := (.advance 0 2 t60093)
theorem t30593_ok : checkTreeNode 11 72 8 [7,1,4,0,2,0,6,0,0,3] [] [] t30593 = true := by
  dsimp only [t30593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60093_ok]
  decide +kernel
def t30592 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t30592_ok : checkTreeNode 11 72 8 [0,1,4,0,2,0,6,0,0,3] [7] [] t30592 = true := by
  decide +kernel
def t30591 : CertTree := (.branch false t60087 [(3,t60088),(5,t60089),(6,t60090),(7,t60091),(8,t60092)])
theorem t30591_ok : checkTreeNode 11 72 8 [6,1,4,0,2,0,0,0,0,3] [] [] t30591 = true := by
  dsimp only [t30591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60087_ok,t60088_ok,t60089_ok,t60090_ok,t60091_ok,t60092_ok]
  decide +kernel
def t30559 : CertTree := (.branch false t60016 [(2,t60017),(3,t60018),(5,t60019),(6,t60020),(7,t60021)])
theorem t30559_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,0,0,3,4] [] [] t30559 = true := by
  dsimp only [t30559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60016_ok,t60017_ok,t60018_ok,t60019_ok,t60020_ok,t60021_ok]
  decide +kernel
def t12678 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(1666,p 0x89e68c6287)] [])
theorem t12678_ok : checkTreeNode 11 72 7 [0,1,4,0,2,0,0,0,6,3] [] [] t12678 = true := by
  decide +kernel
def t12677 : CertTree := (.branch false t30598 [(0,t30599),(3,t30600),(5,t30601),(6,t30602),(8,t30603)])
theorem t12677_ok : checkTreeNode 11 72 7 [0,1,4,0,2,0,0,6,0,3] [] [] t12677 = true := by
  dsimp only [t12677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30598_ok,t30599_ok,t30600_ok,t30601_ok,t30602_ok,t30603_ok]
  decide +kernel
def t12676 : CertTree := (.branch false t30592 [(0,t30593),(3,t30594),(5,t30595),(7,t30596),(8,t30597)])
theorem t12676_ok : checkTreeNode 11 72 7 [0,1,4,0,2,0,6,0,0,3] [] [] t12676 = true := by
  dsimp only [t12676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30592_ok,t30593_ok,t30594_ok,t30595_ok,t30596_ok,t30597_ok]
  decide +kernel
def t12675 : CertTree := (.dual 10001 [(455,p 0x1555528e610728f18830c410b),(454,p 0x1555320e610728d18830a410b),(1818,p 0x2a88e7387)] [])
theorem t12675_ok : checkTreeNode 11 72 7 [0,1,4,0,2,6,0,0,0,3] [] [] t12675 = true := by
  decide +kernel
def t12674 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t12674_ok : checkTreeNode 11 72 7 [0,1,4,6,2,0,0,0,0,3] [] [] t12674 = true := by
  decide +kernel
def t12673 : CertTree := (.advance 0 2 t30591)
theorem t12673_ok : checkTreeNode 11 72 7 [6,1,4,0,2,0,0,0,0,3] [] [] t12673 = true := by
  dsimp only [t12673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30591_ok]
  decide +kernel
def t12672 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t12672_ok : checkTreeNode 11 72 7 [0,1,4,0,2,0,0,0,0,3] [6] [] t12672 = true := by
  decide +kernel
def t12664 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12664_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,5,6,3,4] [] [] t12664 = true := by
  decide +kernel
def t12663 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t12663_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,5,0,3,4] [] [] t12663 = true := by
  decide +kernel
def t12662 : CertTree := (.dual 9 [(1,p 0x54a41c890628731058a310b),(1,p 0x21080c6305),(1,p 0x5)] [])
theorem t12662_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,5,0,3,4] [] [] t12662 = true := by
  decide +kernel
def t12661 : CertTree := (.conflictDup 1 3 8 10)
theorem t12661_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,5,0,3,4] [] [] t12661 = true := by
  decide +kernel
def t12660 : CertTree := (.conflictDup 0 2 8 10)
theorem t12660_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,5,0,3,4] [] [] t12660 = true := by
  decide +kernel
def t12659 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12659_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,5,0,3,4] [6] [] t12659 = true := by
  decide +kernel
def t12658 : CertTree := (.advance 8 10 t30559)
theorem t12658_ok : checkTreeNode 11 72 7 [5,1,0,0,2,0,0,0,3,4] [] [] t12658 = true := by
  dsimp only [t12658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30559_ok]
  decide +kernel
def t4001 : CertTree := (.dual 10002 [(526,p 0xaaa890628731068c310b),(527,p 0xaaa78e628731058a3109),(1579,p 0x2278c6305),(1052,p 0x108405)] [])
theorem t4001_ok : checkTreeNode 11 72 6 [0,1,0,4,2,0,0,0,5,3] [] [] t4001 = true := by
  decide +kernel
def t4000 : CertTree := (.dual 10002 [(426,p 0x1529282a990628831068c310b),(212,p 0x1529282a990628831058a310b),(426,p 0x1529282a88e628631058a3109),(213,p 0x1525280c6305),(2340,p 0x129485)] [])
theorem t4000_ok : checkTreeNode 11 72 6 [0,1,0,4,2,0,0,5,0,3] [] [] t4000 = true := by
  decide +kernel
def t3999 : CertTree := (.dual 10000 [(1111,p 0x1554a41c890628831058a310b),(1111,p 0x149483),(3334,p 0x3)] [])
theorem t3999_ok : checkTreeNode 11 72 6 [0,1,0,4,2,0,5,0,0,3] [] [] t3999 = true := by
  decide +kernel
def t3998 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t3998_ok : checkTreeNode 11 72 6 [0,1,0,4,2,5,0,0,0,3] [] [] t3998 = true := by
  decide +kernel
def t3997 : CertTree := (.conflictDup 1 3 3 5)
theorem t3997_ok : checkTreeNode 11 72 6 [0,1,5,4,2,0,0,0,0,3] [] [] t3997 = true := by
  decide +kernel
def t3996 : CertTree := (.conflictDup 0 2 3 5)
theorem t3996_ok : checkTreeNode 11 72 6 [5,1,0,4,2,0,0,0,0,3] [] [] t3996 = true := by
  decide +kernel
def t3995 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t3995_ok : checkTreeNode 11 72 6 [0,1,0,4,2,0,0,0,0,3] [5] [] t3995 = true := by
  decide +kernel
def t3994 : CertTree := (.branch false t12672 [(0,t12673),(3,t12674),(5,t12675),(6,t12676),(7,t12677),(8,t12678)])
theorem t3994_ok : checkTreeNode 11 72 6 [0,1,4,0,2,0,0,0,0,3] [] [] t3994 = true := by
  dsimp only [t3994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12672_ok,t12673_ok,t12674_ok,t12675_ok,t12676_ok,t12677_ok,t12678_ok]
  decide +kernel
def t3992 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t3992_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,5,3,4] [] [] t3992 = true := by
  decide +kernel
def t3991 : CertTree := (.branch false t12659 [(0,t12660),(2,t12661),(3,t12662),(5,t12663),(7,t12664)])
theorem t3991_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,5,0,3,4] [] [] t3991 = true := by
  dsimp only [t3991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12659_ok,t12660_ok,t12661_ok,t12662_ok,t12663_ok,t12664_ok]
  decide +kernel
def t3990 : CertTree := (.conflictDup 4 6 8 10)
theorem t3990_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,0,0,3,4] [] [] t3990 = true := by
  decide +kernel
def t3989 : CertTree := (.conflictDup 3 5 8 10)
theorem t3989_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,0,0,3,4] [] [] t3989 = true := by
  decide +kernel
def t3988 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(833,p 0x99e68c6287),(833,p 0x1e68c6285),(834,p 0x3)] [])
theorem t3988_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,0,0,3,4] [] [] t3988 = true := by
  decide +kernel
def t3987 : CertTree := (.advance 0 2 t12658)
theorem t3987_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,0,0,3,4] [] [] t3987 = true := by
  dsimp only [t3987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12658_ok]
  decide +kernel
def t3986 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t3986_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,0,0,3,4] [5] [] t3986 = true := by
  decide +kernel
def t925 : CertTree := (.branch false t3995 [(0,t3996),(2,t3997),(5,t3998),(6,t3999),(7,t4000),(8,t4001)])
theorem t925_ok : checkTreeNode 11 72 5 [0,1,0,4,2,0,0,0,0,3] [] [] t925 = true := by
  dsimp only [t925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3995_ok,t3996_ok,t3997_ok,t3998_ok,t3999_ok,t4000_ok,t4001_ok]
  decide +kernel
def t924 : CertTree := (.advance 1 3 t3994)
theorem t924_ok : checkTreeNode 11 72 5 [0,1,4,0,2,0,0,0,0,3] [] [] t924 = true := by
  dsimp only [t924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3994_ok]
  decide +kernel
def t922 : CertTree := (.dual 30 [(1,p 0x55555520c51e68a310b),(2,p 0x5555511cc51a5883109),(2,p 0x5553cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t922_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,0,0,3] [4] [] t922 = true := by
  decide +kernel
def t921 : CertTree := (.branch false t3986 [(0,t3987),(2,t3988),(3,t3989),(5,t3990),(6,t3991),(7,t3992)])
theorem t921_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,0,3,4] [] [] t921 = true := by
  dsimp only [t921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3986_ok,t3987_ok,t3988_ok,t3989_ok,t3990_ok,t3991_ok,t3992_ok]
  decide +kernel
end Pure11L72
