import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225468 : CertTree := (.conflictDup 3 6 6 8)
theorem t225468_ok : checkTreeNode 11 72 15 [2,0,5,11,1,8,14,6,4,3] [] [] t225468 = true := by
  decide +kernel
def t225467 : CertTree := (.conflictDup 0 2 2 4)
theorem t225467_ok : checkTreeNode 11 72 15 [2,14,5,11,1,8,0,6,4,3] [] [] t225467 = true := by
  decide +kernel
def t225466 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t225466_ok : checkTreeNode 11 72 15 [2,0,5,11,1,8,0,6,4,3] [14] [] t225466 = true := by
  decide +kernel
def t225465 : CertTree := (.conflictDup 5 7 7 10)
theorem t225465_ok : checkTreeNode 11 72 15 [2,6,5,0,1,9,12,14,4,3] [] [] t225465 = true := by
  decide +kernel
def t225464 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t225464_ok : checkTreeNode 11 72 15 [2,6,5,14,1,9,12,0,4,3] [] [] t225464 = true := by
  decide +kernel
def t225463 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225463_ok : checkTreeNode 11 72 15 [2,6,5,0,1,9,12,0,4,3] [14] [] t225463 = true := by
  decide +kernel
def t225462 : CertTree := (.conflictDup 0 3 6 9)
theorem t225462_ok : checkTreeNode 11 72 15 [2,11,10,0,1,6,14,4,5,3] [] [] t225462 = true := by
  decide +kernel
def t225461 : CertTree := (.conflictDup 1 3 3 6)
theorem t225461_ok : checkTreeNode 11 72 15 [2,11,10,14,1,6,0,4,5,3] [] [] t225461 = true := by
  decide +kernel
def t225460 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t225460_ok : checkTreeNode 11 72 15 [2,11,10,0,1,6,0,4,5,3] [14] [] t225460 = true := by
  decide +kernel
def t219516 : CertTree := (.branch false t225466 [(1,t225467),(6,t225468)])
theorem t219516_ok : checkTreeNode 11 72 14 [2,0,5,11,1,8,0,6,4,3] [] [] t219516 = true := by
  dsimp only [t219516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225466_ok,t225467_ok,t225468_ok]
  decide +kernel
def t219515 : CertTree := (.branch false t225463 [(3,t225464),(7,t225465)])
theorem t219515_ok : checkTreeNode 11 72 14 [2,6,5,0,1,9,12,0,4,3] [] [] t219515 = true := by
  dsimp only [t219515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225463_ok,t225464_ok,t225465_ok]
  decide +kernel
def t219514 : CertTree := (.branch false t225460 [(3,t225461),(6,t225462)])
theorem t219514_ok : checkTreeNode 11 72 14 [2,11,10,0,1,6,0,4,5,3] [] [] t219514 = true := by
  dsimp only [t219514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225460_ok,t225461_ok,t225462_ok]
  decide +kernel
def t219513 : CertTree := (.conflictDup 1 3 6 8)
theorem t219513_ok : checkTreeNode 11 72 14 [2,7,10,0,1,5,13,4,8,3] [] [] t219513 = true := by
  decide +kernel
def t219512 : CertTree := (.conflictDup 0 3 3 6)
theorem t219512_ok : checkTreeNode 11 72 14 [2,7,10,13,1,5,0,4,8,3] [] [] t219512 = true := by
  decide +kernel
def t219511 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t219511_ok : checkTreeNode 11 72 14 [2,7,10,0,1,5,0,4,8,3] [13] [] t219511 = true := by
  decide +kernel
def t206312 : CertTree := (.conflictDup 3 5 7 10)
theorem t206312_ok : checkTreeNode 11 72 13 [2,0,5,12,1,8,11,6,4,3] [] [] t206312 = true := by
  decide +kernel
def t206311 : CertTree := (.conflictDup 1 3 6 8)
theorem t206311_ok : checkTreeNode 11 72 13 [2,12,5,0,1,8,11,6,4,3] [] [] t206311 = true := by
  decide +kernel
def t206310 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t206310_ok : checkTreeNode 11 72 13 [2,0,5,0,1,8,11,6,4,3] [12] [] t206310 = true := by
  decide +kernel
def t206309 : CertTree := (.advance 7 10 t219516)
theorem t206309_ok : checkTreeNode 11 72 13 [2,0,5,11,1,8,0,6,4,3] [] [] t206309 = true := by
  dsimp only [t206309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219516_ok]
  decide +kernel
def t206308 : CertTree := (.conflictDup 0 3 4 6)
theorem t206308_ok : checkTreeNode 11 72 13 [2,6,5,0,1,12,9,10,4,3] [] [] t206308 = true := by
  decide +kernel
def t206307 : CertTree := (.conflictDup 2 4 7 10)
theorem t206307_ok : checkTreeNode 11 72 13 [2,6,5,12,1,0,9,10,4,3] [] [] t206307 = true := by
  decide +kernel
def t206306 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t206306_ok : checkTreeNode 11 72 13 [2,6,5,0,1,0,9,10,4,3] [12] [] t206306 = true := by
  decide +kernel
def t206305 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t206305_ok : checkTreeNode 11 72 13 [2,6,5,0,1,9,0,12,4,3] [] [] t206305 = true := by
  decide +kernel
def t206304 : CertTree := (.advance 0 3 t219515)
theorem t206304_ok : checkTreeNode 11 72 13 [2,6,5,0,1,9,12,0,4,3] [] [] t206304 = true := by
  dsimp only [t206304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219515_ok]
  decide +kernel
def t206303 : CertTree := (.conflictDup 0 3 3 5)
theorem t206303_ok : checkTreeNode 11 72 13 [2,6,5,12,1,9,0,0,4,3] [] [] t206303 = true := by
  decide +kernel
def t206302 : CertTree := (.dual 9999 [(345,p 0x2aa90730839468c41862082902),(1034,p 0x154c739839ca2c520c2904),(1380,p 0x2239ce)] [])
theorem t206302_ok : checkTreeNode 11 72 13 [2,6,5,0,1,9,0,0,4,3] [12] [] t206302 = true := by
  decide +kernel
def t206301 : CertTree := (.advance 0 2 t219514)
theorem t206301_ok : checkTreeNode 11 72 13 [2,11,10,0,1,6,0,4,5,3] [] [] t206301 = true := by
  dsimp only [t206301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219514_ok]
  decide +kernel
def t206300 : CertTree := (.branch false t219511 [(3,t219512),(6,t219513)])
theorem t206300_ok : checkTreeNode 11 72 13 [2,7,10,0,1,5,0,4,8,3] [] [] t206300 = true := by
  dsimp only [t206300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219511_ok,t219512_ok,t219513_ok]
  decide +kernel
def t181582 : CertTree := (.branch false t206310 [(1,t206311),(3,t206312)])
theorem t181582_ok : checkTreeNode 11 72 12 [2,0,5,0,1,8,11,6,4,3] [] [] t181582 = true := by
  dsimp only [t181582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206310_ok,t206311_ok,t206312_ok]
  decide +kernel
def t181581 : CertTree := (.advance 3 5 t206309)
theorem t181581_ok : checkTreeNode 11 72 12 [2,0,5,11,1,8,0,6,4,3] [] [] t181581 = true := by
  dsimp only [t181581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206309_ok]
  decide +kernel
def t181580 : CertTree := (.conflictDup 0 2 7 10)
theorem t181580_ok : checkTreeNode 11 72 12 [2,11,5,0,1,8,0,6,4,3] [] [] t181580 = true := by
  decide +kernel
def t181579 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t181579_ok : checkTreeNode 11 72 12 [2,0,5,0,1,8,0,6,4,3] [11] [] t181579 = true := by
  decide +kernel
def t181578 : CertTree := (.branch false t206306 [(3,t206307),(5,t206308)])
theorem t181578_ok : checkTreeNode 11 72 12 [2,6,5,0,1,0,9,10,4,3] [] [] t181578 = true := by
  dsimp only [t181578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206306_ok,t206307_ok,t206308_ok]
  decide +kernel
def t181577 : CertTree := (.branch false t206302 [(3,t206303),(6,t206304),(7,t206305)])
theorem t181577_ok : checkTreeNode 11 72 12 [2,6,5,0,1,9,0,0,4,3] [] [] t181577 = true := by
  dsimp only [t181577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206302_ok,t206303_ok,t206304_ok,t206305_ok]
  decide +kernel
def t181576 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t181576_ok : checkTreeNode 11 72 12 [2,0,10,0,1,6,11,4,5,3] [] [] t181576 = true := by
  decide +kernel
def t181575 : CertTree := (.conflictDup 3 5 7 10)
theorem t181575_ok : checkTreeNode 11 72 12 [2,0,10,11,1,6,0,4,5,3] [] [] t181575 = true := by
  decide +kernel
def t181574 : CertTree := (.advance 7 10 t206301)
theorem t181574_ok : checkTreeNode 11 72 12 [2,11,10,0,1,6,0,4,5,3] [] [] t181574 = true := by
  dsimp only [t181574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206301_ok]
  decide +kernel
def t181573 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t181573_ok : checkTreeNode 11 72 12 [2,0,10,0,1,6,0,4,5,3] [11] [] t181573 = true := by
  decide +kernel
def t181572 : CertTree := (.conflictDup 5 7 7 10)
theorem t181572_ok : checkTreeNode 11 72 12 [2,8,7,0,1,5,11,4,9,3] [] [] t181572 = true := by
  decide +kernel
def t181571 : CertTree := (.conflictDup 3 5 8 10)
theorem t181571_ok : checkTreeNode 11 72 12 [2,8,7,11,1,5,0,4,9,3] [] [] t181571 = true := by
  decide +kernel
def t181570 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t181570_ok : checkTreeNode 11 72 12 [2,8,7,0,1,5,0,4,9,3] [11] [] t181570 = true := by
  decide +kernel
def t181569 : CertTree := (.advance 7 9 t206300)
theorem t181569_ok : checkTreeNode 11 72 12 [2,7,10,0,1,5,0,4,8,3] [] [] t181569 = true := by
  dsimp only [t181569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206300_ok]
  decide +kernel
def t148178 : CertTree := (.branch false t181579 [(1,t181580),(3,t181581),(6,t181582)])
theorem t148178_ok : checkTreeNode 11 72 11 [2,0,5,0,1,8,0,6,4,3] [] [] t148178 = true := by
  dsimp only [t148178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181579_ok,t181580_ok,t181581_ok,t181582_ok]
  decide +kernel
def t148177 : CertTree := (.conflictDup 5 7 7 9)
theorem t148177_ok : checkTreeNode 11 72 11 [2,0,5,0,1,8,6,10,4,3] [] [] t148177 = true := by
  decide +kernel
def t148176 : CertTree := (.conflictDup 2 4 4 7)
theorem t148176_ok : checkTreeNode 11 72 11 [2,0,5,10,1,8,6,0,4,3] [] [] t148176 = true := by
  decide +kernel
def t148175 : CertTree := (.conflictDup 1 3 4 7)
theorem t148175_ok : checkTreeNode 11 72 11 [2,10,5,0,1,8,6,0,4,3] [] [] t148175 = true := by
  decide +kernel
def t148174 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t148174_ok : checkTreeNode 11 72 11 [2,0,5,0,1,8,6,0,4,3] [10] [] t148174 = true := by
  decide +kernel
def t148173 : CertTree := (.conflictDup 2 5 7 9)
theorem t148173_ok : checkTreeNode 11 72 11 [2,0,5,8,1,0,6,10,4,3] [] [] t148173 = true := by
  decide +kernel
def t148172 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t148172_ok : checkTreeNode 11 72 11 [2,0,5,8,1,10,6,0,4,3] [] [] t148172 = true := by
  decide +kernel
def t148171 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148171_ok : checkTreeNode 11 72 11 [2,10,5,8,1,0,6,0,4,3] [] [] t148171 = true := by
  decide +kernel
def t148170 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148170_ok : checkTreeNode 11 72 11 [2,0,5,8,1,0,6,0,4,3] [10] [] t148170 = true := by
  decide +kernel
def t148169 : CertTree := (.advance 1 3 t181578)
theorem t148169_ok : checkTreeNode 11 72 11 [2,6,5,0,1,0,9,10,4,3] [] [] t148169 = true := by
  dsimp only [t148169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181578_ok]
  decide +kernel
def t148168 : CertTree := (.conflictDup 1 3 4 6)
theorem t148168_ok : checkTreeNode 11 72 11 [2,6,5,0,1,10,9,0,4,3] [] [] t148168 = true := by
  decide +kernel
def t148167 : CertTree := (.conflictDup 1 3 3 5)
theorem t148167_ok : checkTreeNode 11 72 11 [2,6,5,10,1,0,9,0,4,3] [] [] t148167 = true := by
  decide +kernel
def t148166 : CertTree := (.dual 10001 [(476,p 0x2a520e3c731468a41852082902),(1429,p 0xa92838f1cc5162906)] [])
theorem t148166_ok : checkTreeNode 11 72 11 [2,6,5,0,1,0,9,0,4,3] [10] [] t148166 = true := by
  decide +kernel
def t148165 : CertTree := (.advance 1 3 t181577)
theorem t148165_ok : checkTreeNode 11 72 11 [2,6,5,0,1,9,0,0,4,3] [] [] t148165 = true := by
  dsimp only [t148165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181577_ok]
  decide +kernel
def t148164 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t148164_ok : checkTreeNode 11 72 11 [2,0,0,0,1,6,10,4,5,3] [] [] t148164 = true := by
  decide +kernel
def t148163 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t148163_ok : checkTreeNode 11 72 11 [2,0,0,10,1,6,0,4,5,3] [] [] t148163 = true := by
  decide +kernel
def t148162 : CertTree := (.branch false t181573 [(1,t181574),(3,t181575),(6,t181576)])
theorem t148162_ok : checkTreeNode 11 72 11 [2,0,10,0,1,6,0,4,5,3] [] [] t148162 = true := by
  dsimp only [t148162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181573_ok,t181574_ok,t181575_ok,t181576_ok]
  decide +kernel
def t148161 : CertTree := (.conflictDup 0 2 7 10)
theorem t148161_ok : checkTreeNode 11 72 11 [2,10,0,0,1,6,0,4,5,3] [] [] t148161 = true := by
  decide +kernel
def t148160 : CertTree := (.dual 16 [(1,p 0x2a49cc24e51a6962882),(2,p 0x24e71638e1082),(1,p 0x1638a1082),(1,p 0x18c6)] [])
theorem t148160_ok : checkTreeNode 11 72 11 [2,0,0,0,1,6,0,4,5,3] [10] [] t148160 = true := by
  decide +kernel
def t148159 : CertTree := (.conflictDup 4 6 8 10)
theorem t148159_ok : checkTreeNode 11 72 11 [2,0,0,6,1,10,5,4,8,3] [] [] t148159 = true := by
  decide +kernel
def t148158 : CertTree := (.conflictDup 2 5 6 9)
theorem t148158_ok : checkTreeNode 11 72 11 [2,0,10,6,1,0,5,4,8,3] [] [] t148158 = true := by
  decide +kernel
def t148157 : CertTree := (.conflictDup 0 2 7 9)
theorem t148157_ok : checkTreeNode 11 72 11 [2,10,0,6,1,0,5,4,8,3] [] [] t148157 = true := by
  decide +kernel
def t148156 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t148156_ok : checkTreeNode 11 72 11 [2,0,0,6,1,0,5,4,8,3] [10] [] t148156 = true := by
  decide +kernel
def t148155 : CertTree := (.conflictDup 1 3 8 10)
theorem t148155_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,5,4,10,3] [] [] t148155 = true := by
  decide +kernel
def t148154 : CertTree := (.conflictDup 0 3 5 7)
theorem t148154_ok : checkTreeNode 11 72 11 [2,6,7,0,1,10,5,4,0,3] [] [] t148154 = true := by
  decide +kernel
def t148153 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t148153_ok : checkTreeNode 11 72 11 [2,6,7,10,1,0,5,4,0,3] [] [] t148153 = true := by
  decide +kernel
def t148152 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148152_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,5,4,0,3] [10] [] t148152 = true := by
  decide +kernel
def t148151 : CertTree := (.branch false t181570 [(3,t181571),(6,t181572)])
theorem t148151_ok : checkTreeNode 11 72 11 [2,8,7,0,1,5,0,4,9,3] [] [] t148151 = true := by
  dsimp only [t148151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181570_ok,t181571_ok,t181572_ok]
  decide +kernel
def t148150 : CertTree := (.conflictDup 5 7 7 10)
theorem t148150_ok : checkTreeNode 11 72 11 [2,7,0,0,1,5,10,4,8,3] [] [] t148150 = true := by
  decide +kernel
def t148149 : CertTree := (.conflictDup 3 5 8 10)
theorem t148149_ok : checkTreeNode 11 72 11 [2,7,0,10,1,5,0,4,8,3] [] [] t148149 = true := by
  decide +kernel
def t148148 : CertTree := (.advance 8 10 t181569)
theorem t148148_ok : checkTreeNode 11 72 11 [2,7,10,0,1,5,0,4,8,3] [] [] t148148 = true := by
  dsimp only [t148148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181569_ok]
  decide +kernel
def t148147 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t148147_ok : checkTreeNode 11 72 11 [2,7,0,0,1,5,0,4,8,3] [10] [] t148147 = true := by
  decide +kernel
def t148146 : CertTree := (.conflictDup 0 3 7 10)
theorem t148146_ok : checkTreeNode 11 72 11 [2,7,8,0,1,5,0,4,10,3] [] [] t148146 = true := by
  decide +kernel
def t148145 : CertTree := (.conflictDup 1 3 5 7)
theorem t148145_ok : checkTreeNode 11 72 11 [2,7,8,0,1,5,10,4,0,3] [] [] t148145 = true := by
  decide +kernel
def t148144 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t148144_ok : checkTreeNode 11 72 11 [2,7,8,10,1,5,0,4,0,3] [] [] t148144 = true := by
  decide +kernel
def t148143 : CertTree := (.dual 9996 [(714,p 0x54a4a0a94730a39478e41862083102),(715,p 0x2a4a50)] [])
theorem t148143_ok : checkTreeNode 11 72 11 [2,7,8,0,1,5,0,4,0,3] [10] [] t148143 = true := by
  decide +kernel
def t108879 : CertTree := (.advance 7 9 t148178)
theorem t108879_ok : checkTreeNode 11 72 10 [2,0,5,0,1,8,0,6,4,3] [] [] t108879 = true := by
  dsimp only [t108879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148178_ok]
  decide +kernel
def t108878 : CertTree := (.branch false t148174 [(1,t148175),(3,t148176),(7,t148177)])
theorem t108878_ok : checkTreeNode 11 72 10 [2,0,5,0,1,8,6,0,4,3] [] [] t108878 = true := by
  dsimp only [t108878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148174_ok,t148175_ok,t148176_ok,t148177_ok]
  decide +kernel
def t108877 : CertTree := (.branch false t148170 [(1,t148171),(5,t148172),(7,t148173)])
theorem t108877_ok : checkTreeNode 11 72 10 [2,0,5,8,1,0,6,0,4,3] [] [] t108877 = true := by
  dsimp only [t108877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148170_ok,t148171_ok,t148172_ok,t148173_ok]
  decide +kernel
def t108876 : CertTree := (.conflictDup 1 3 7 9)
theorem t108876_ok : checkTreeNode 11 72 10 [2,8,5,0,1,0,6,9,4,3] [] [] t108876 = true := by
  decide +kernel
def t108875 : CertTree := (.conflictDup 0 3 5 7)
theorem t108875_ok : checkTreeNode 11 72 10 [2,8,5,0,1,9,6,0,4,3] [] [] t108875 = true := by
  decide +kernel
def t108874 : CertTree := (.conflictDup 0 2 3 5)
theorem t108874_ok : checkTreeNode 11 72 10 [2,8,5,9,1,0,6,0,4,3] [] [] t108874 = true := by
  decide +kernel
def t108873 : CertTree := (.dual 5 [(1,p 0xa92838f1cc5162906),(1,p 0x63182108)] [])
theorem t108873_ok : checkTreeNode 11 72 10 [2,8,5,0,1,0,6,0,4,3] [9] [] t108873 = true := by
  decide +kernel
def t108872 : CertTree := (.conflictDup 0 3 7 9)
theorem t108872_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,0,9,4,3] [] [] t108872 = true := by
  decide +kernel
def t108871 : CertTree := (.branch false t148166 [(3,t148167),(5,t148168),(7,t148169)])
theorem t108871_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,9,0,4,3] [] [] t108871 = true := by
  dsimp only [t108871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148166_ok,t148167_ok,t148168_ok,t148169_ok]
  decide +kernel
def t108870 : CertTree := (.advance 4 6 t148165)
theorem t108870_ok : checkTreeNode 11 72 10 [2,6,5,0,1,9,0,0,4,3] [] [] t108870 = true := by
  dsimp only [t108870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148165_ok]
  decide +kernel
def t108869 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t108869_ok : checkTreeNode 11 72 10 [2,6,5,9,1,0,0,0,4,3] [] [] t108869 = true := by
  decide +kernel
def t108868 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t108868_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,0,0,4,3] [9] [] t108868 = true := by
  decide +kernel
def t108867 : CertTree := (.branch false t148160 [(1,t148161),(2,t148162),(3,t148163),(6,t148164)])
theorem t108867_ok : checkTreeNode 11 72 10 [2,0,0,0,1,6,0,4,5,3] [] [] t108867 = true := by
  dsimp only [t108867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148160_ok,t148161_ok,t148162_ok,t148163_ok,t148164_ok]
  decide +kernel
def t108866 : CertTree := (.branch false t148156 [(1,t148157),(2,t148158),(5,t148159)])
theorem t108866_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,5,4,8,3] [] [] t108866 = true := by
  dsimp only [t108866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148156_ok,t148157_ok,t148158_ok,t148159_ok]
  decide +kernel
def t108865 : CertTree := (.branch false t148152 [(3,t148153),(5,t148154),(8,t148155)])
theorem t108865_ok : checkTreeNode 11 72 10 [2,6,7,0,1,0,5,4,0,3] [] [] t108865 = true := by
  dsimp only [t108865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148152_ok,t148153_ok,t148154_ok,t148155_ok]
  decide +kernel
def t108864 : CertTree := (.conflictDup 5 7 7 10)
theorem t108864_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,9,4,7,3] [] [] t108864 = true := by
  decide +kernel
def t108863 : CertTree := (.conflictDup 3 5 8 10)
theorem t108863_ok : checkTreeNode 11 72 10 [2,0,8,9,1,5,0,4,7,3] [] [] t108863 = true := by
  decide +kernel
def t108862 : CertTree := (.conflictDup 0 2 7 9)
theorem t108862_ok : checkTreeNode 11 72 10 [2,9,8,0,1,5,0,4,7,3] [] [] t108862 = true := by
  decide +kernel
def t108861 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108861_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,0,4,7,3] [9] [] t108861 = true := by
  decide +kernel
def t108860 : CertTree := (.conflictDup 4 7 7 10)
theorem t108860_ok : checkTreeNode 11 72 10 [2,0,7,0,1,5,9,4,8,3] [] [] t108860 = true := by
  decide +kernel
def t108859 : CertTree := (.conflictDup 3 6 7 10)
theorem t108859_ok : checkTreeNode 11 72 10 [2,0,7,9,1,5,0,4,8,3] [] [] t108859 = true := by
  decide +kernel
def t108858 : CertTree := (.conflictDup 0 2 8 10)
theorem t108858_ok : checkTreeNode 11 72 10 [2,9,7,0,1,5,0,4,8,3] [] [] t108858 = true := by
  decide +kernel
def t108857 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108857_ok : checkTreeNode 11 72 10 [2,0,7,0,1,5,0,4,8,3] [9] [] t108857 = true := by
  decide +kernel
def t108856 : CertTree := (.advance 0 2 t148151)
theorem t108856_ok : checkTreeNode 11 72 10 [2,8,7,0,1,5,0,4,9,3] [] [] t108856 = true := by
  dsimp only [t108856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148151_ok]
  decide +kernel
def t108855 : CertTree := (.conflictDup 1 3 4 7)
theorem t108855_ok : checkTreeNode 11 72 10 [2,8,7,0,1,5,9,4,0,3] [] [] t108855 = true := by
  decide +kernel
def t108854 : CertTree := (.conflictDup 1 3 3 6)
theorem t108854_ok : checkTreeNode 11 72 10 [2,8,7,9,1,5,0,4,0,3] [] [] t108854 = true := by
  decide +kernel
def t108853 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108853_ok : checkTreeNode 11 72 10 [2,8,7,0,1,5,0,4,0,3] [9] [] t108853 = true := by
  decide +kernel
def t108852 : CertTree := (.branch false t148147 [(2,t148148),(3,t148149),(6,t148150)])
theorem t108852_ok : checkTreeNode 11 72 10 [2,7,0,0,1,5,0,4,8,3] [] [] t108852 = true := by
  dsimp only [t108852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148147_ok,t148148_ok,t148149_ok,t148150_ok]
  decide +kernel
def t108851 : CertTree := (.branch false t148143 [(3,t148144),(6,t148145),(8,t148146)])
theorem t108851_ok : checkTreeNode 11 72 10 [2,7,8,0,1,5,0,4,0,3] [] [] t108851 = true := by
  dsimp only [t108851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148143_ok,t148144_ok,t148145_ok,t148146_ok]
  decide +kernel
def t69370 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69370_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,8,6,4,3] [] [] t69370 = true := by
  decide +kernel
def t69369 : CertTree := (.advance 4 6 t108879)
theorem t69369_ok : checkTreeNode 11 72 9 [2,0,5,0,1,8,0,6,4,3] [] [] t69369 = true := by
  dsimp only [t69369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108879_ok]
  decide +kernel
def t69368 : CertTree := (.conflictDup 2 4 7 10)
theorem t69368_ok : checkTreeNode 11 72 9 [2,0,5,8,1,0,0,6,4,3] [] [] t69368 = true := by
  decide +kernel
def t69367 : CertTree := (.conflictDup 1 3 7 10)
theorem t69367_ok : checkTreeNode 11 72 9 [2,8,5,0,1,0,0,6,4,3] [] [] t69367 = true := by
  decide +kernel
def t69366 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t69366_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,0,6,4,3] [8] [] t69366 = true := by
  decide +kernel
def t69365 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69365_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,6,8,4,3] [] [] t69365 = true := by
  decide +kernel
def t69364 : CertTree := (.advance 4 6 t108878)
theorem t69364_ok : checkTreeNode 11 72 9 [2,0,5,0,1,8,6,0,4,3] [] [] t69364 = true := by
  dsimp only [t69364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108878_ok]
  decide +kernel
def t69363 : CertTree := (.advance 3 5 t108877)
theorem t69363_ok : checkTreeNode 11 72 9 [2,0,5,8,1,0,6,0,4,3] [] [] t69363 = true := by
  dsimp only [t69363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108877_ok]
  decide +kernel
def t69362 : CertTree := (.branch false t108873 [(3,t108874),(5,t108875),(7,t108876)])
theorem t69362_ok : checkTreeNode 11 72 9 [2,8,5,0,1,0,6,0,4,3] [] [] t69362 = true := by
  dsimp only [t69362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108873_ok,t108874_ok,t108875_ok,t108876_ok]
  decide +kernel
def t69361 : CertTree := (.dual 10000 [(769,p 0x54a41ca90628f1883162882),(385,p 0x54a41c78e628b14830e1882)] [])
theorem t69361_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,6,0,4,3] [8] [] t69361 = true := by
  decide +kernel
def t69360 : CertTree := (.branch false t108868 [(3,t108869),(5,t108870),(6,t108871),(7,t108872)])
theorem t69360_ok : checkTreeNode 11 72 9 [2,6,5,0,1,0,0,0,4,3] [] [] t69360 = true := by
  dsimp only [t69360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108868_ok,t108869_ok,t108870_ok,t108871_ok,t108872_ok]
  decide +kernel
def t69359 : CertTree := (.advance 7 9 t108867)
theorem t69359_ok : checkTreeNode 11 72 9 [2,0,0,0,1,6,0,4,5,3] [] [] t69359 = true := by
  dsimp only [t69359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108867_ok]
  decide +kernel
def t69358 : CertTree := (.advance 6 8 t108866)
theorem t69358_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,5,4,8,3] [] [] t69358 = true := by
  dsimp only [t69358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108866_ok]
  decide +kernel
def t69357 : CertTree := (.conflictDup 4 6 6 8)
theorem t69357_ok : checkTreeNode 11 72 9 [2,0,0,6,1,8,5,4,0,3] [] [] t69357 = true := by
  decide +kernel
def t69356 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t69356_ok : checkTreeNode 11 72 9 [2,0,8,6,1,0,5,4,0,3] [] [] t69356 = true := by
  decide +kernel
def t69355 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69355_ok : checkTreeNode 11 72 9 [2,8,0,6,1,0,5,4,0,3] [] [] t69355 = true := by
  decide +kernel
def t69354 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t69354_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,5,4,0,3] [8] [] t69354 = true := by
  decide +kernel
def t69353 : CertTree := (.advance 6 8 t108865)
theorem t69353_ok : checkTreeNode 11 72 9 [2,6,7,0,1,0,5,4,0,3] [] [] t69353 = true := by
  dsimp only [t69353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108865_ok]
  decide +kernel
def t69352 : CertTree := (.conflictDup 4 7 7 10)
theorem t69352_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,8,4,7,3] [] [] t69352 = true := by
  decide +kernel
def t69351 : CertTree := (.conflictDup 3 6 7 10)
theorem t69351_ok : checkTreeNode 11 72 9 [2,0,0,8,1,5,0,4,7,3] [] [] t69351 = true := by
  decide +kernel
def t69350 : CertTree := (.branch false t108861 [(1,t108862),(3,t108863),(6,t108864)])
theorem t69350_ok : checkTreeNode 11 72 9 [2,0,8,0,1,5,0,4,7,3] [] [] t69350 = true := by
  dsimp only [t69350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108861_ok,t108862_ok,t108863_ok,t108864_ok]
  decide +kernel
def t69349 : CertTree := (.conflictDup 0 2 8 10)
theorem t69349_ok : checkTreeNode 11 72 9 [2,8,0,0,1,5,0,4,7,3] [] [] t69349 = true := by
  decide +kernel
def t69348 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t69348_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,0,4,7,3] [8] [] t69348 = true := by
  decide +kernel
def t69347 : CertTree := (.branch false t108857 [(1,t108858),(3,t108859),(6,t108860)])
theorem t69347_ok : checkTreeNode 11 72 9 [2,0,7,0,1,5,0,4,8,3] [] [] t69347 = true := by
  dsimp only [t69347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108857_ok,t108858_ok,t108859_ok,t108860_ok]
  decide +kernel
def t69346 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69346_ok : checkTreeNode 11 72 9 [2,0,7,0,1,5,8,4,0,3] [] [] t69346 = true := by
  decide +kernel
def t69345 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t69345_ok : checkTreeNode 11 72 9 [2,0,7,8,1,5,0,4,0,3] [] [] t69345 = true := by
  decide +kernel
def t69344 : CertTree := (.branch false t108853 [(3,t108854),(6,t108855),(8,t108856)])
theorem t69344_ok : checkTreeNode 11 72 9 [2,8,7,0,1,5,0,4,0,3] [] [] t69344 = true := by
  dsimp only [t69344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108853_ok,t108854_ok,t108855_ok,t108856_ok]
  decide +kernel
def t69343 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69343_ok : checkTreeNode 11 72 9 [2,0,7,0,1,5,0,4,0,3] [8] [] t69343 = true := by
  decide +kernel
def t69342 : CertTree := (.advance 0 2 t108852)
theorem t69342_ok : checkTreeNode 11 72 9 [2,7,0,0,1,5,0,4,8,3] [] [] t69342 = true := by
  dsimp only [t69342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108852_ok]
  decide +kernel
def t69341 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614929134518828c2),(715,p 0xa94940b1c318818c2)] [])
theorem t69341_ok : checkTreeNode 11 72 9 [2,7,0,0,1,5,8,4,0,3] [] [] t69341 = true := by
  decide +kernel
def t69340 : CertTree := (.conflictDup 0 2 3 5)
theorem t69340_ok : checkTreeNode 11 72 9 [2,7,0,8,1,5,0,4,0,3] [] [] t69340 = true := by
  decide +kernel
def t69339 : CertTree := (.advance 0 2 t108851)
theorem t69339_ok : checkTreeNode 11 72 9 [2,7,8,0,1,5,0,4,0,3] [] [] t69339 = true := by
  dsimp only [t69339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108851_ok]
  decide +kernel
def t69338 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t69338_ok : checkTreeNode 11 72 9 [2,7,0,0,1,5,0,4,0,3] [8] [] t69338 = true := by
  decide +kernel
def t37590 : CertTree := (.branch false t69366 [(1,t69367),(3,t69368),(5,t69369),(6,t69370)])
theorem t37590_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,0,6,4,3] [] [] t37590 = true := by
  dsimp only [t37590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69366_ok,t69367_ok,t69368_ok,t69369_ok,t69370_ok]
  decide +kernel
def t37589 : CertTree := (.branch false t69361 [(1,t69362),(3,t69363),(5,t69364),(7,t69365)])
theorem t37589_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,6,0,4,3] [] [] t37589 = true := by
  dsimp only [t37589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69361_ok,t69362_ok,t69363_ok,t69364_ok,t69365_ok]
  decide +kernel
def t37588 : CertTree := (.advance 0 2 t69360)
theorem t37588_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,0,0,4,3] [] [] t37588 = true := by
  dsimp only [t37588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69360_ok]
  decide +kernel
def t37587 : CertTree := (.advance 8 10 t69359)
theorem t37587_ok : checkTreeNode 11 72 8 [2,0,0,0,1,6,0,4,5,3] [] [] t37587 = true := by
  dsimp only [t37587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69359_ok]
  decide +kernel
def t37586 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37586_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,7,4,5,3] [] [] t37586 = true := by
  decide +kernel
def t37585 : CertTree := (.conflictDup 4 6 8 10)
theorem t37585_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,0,4,5,3] [] [] t37585 = true := by
  decide +kernel
def t37584 : CertTree := (.conflictDup 3 5 8 10)
theorem t37584_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,0,4,5,3] [] [] t37584 = true := by
  decide +kernel
def t37583 : CertTree := (.conflictDup 0 2 7 9)
theorem t37583_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,0,4,5,3] [] [] t37583 = true := by
  decide +kernel
def t37582 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37582_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,0,4,5,3] [7] [] t37582 = true := by
  decide +kernel
def t37581 : CertTree := (.branch false t69354 [(1,t69355),(2,t69356),(5,t69357),(8,t69358)])
theorem t37581_ok : checkTreeNode 11 72 8 [2,0,0,6,1,0,5,4,0,3] [] [] t37581 = true := by
  dsimp only [t37581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69354_ok,t69355_ok,t69356_ok,t69357_ok,t69358_ok]
  decide +kernel
def t37580 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37580_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,5,4,7,3] [] [] t37580 = true := by
  decide +kernel
def t37579 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t37579_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,5,4,0,3] [] [] t37579 = true := by
  decide +kernel
def t37578 : CertTree := (.dual 10001 [(1111,p 0x54a4a0524e448314398818c3162882),(556,p 0x1529280a1082),(1111,p 0x4a52)] [])
theorem t37578_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,5,4,0,3] [] [] t37578 = true := by
  decide +kernel
def t37577 : CertTree := (.conflictDup 0 2 6 8)
theorem t37577_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,5,4,0,3] [] [] t37577 = true := by
  decide +kernel
def t37576 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37576_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,5,4,0,3] [7] [] t37576 = true := by
  decide +kernel
def t37575 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t37575_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,5,4,7,3] [] [] t37575 = true := by
  decide +kernel
def t37574 : CertTree := (.conflictDup 0 2 4 6)
theorem t37574_ok : checkTreeNode 11 72 8 [2,6,0,0,1,7,5,4,0,3] [] [] t37574 = true := by
  decide +kernel
def t37573 : CertTree := (.conflictDup 0 2 3 5)
theorem t37573_ok : checkTreeNode 11 72 8 [2,6,0,7,1,0,5,4,0,3] [] [] t37573 = true := by
  decide +kernel
def t37572 : CertTree := (.advance 0 2 t69353)
theorem t37572_ok : checkTreeNode 11 72 8 [2,6,7,0,1,0,5,4,0,3] [] [] t37572 = true := by
  dsimp only [t37572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69353_ok]
  decide +kernel
def t37571 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t37571_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,5,4,0,3] [7] [] t37571 = true := by
  decide +kernel
def t37570 : CertTree := (.branch false t69348 [(1,t69349),(2,t69350),(3,t69351),(6,t69352)])
theorem t37570_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,0,4,7,3] [] [] t37570 = true := by
  dsimp only [t37570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69348_ok,t69349_ok,t69350_ok,t69351_ok,t69352_ok]
  decide +kernel
def t37569 : CertTree := (.dual 10005 [(556,p 0xa94940a49c524c29251e69a3082),(555,p 0x1529281a38e1882),(556,p 0x1529281638e1882)] [])
theorem t37569_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,7,4,0,3] [] [] t37569 = true := by
  decide +kernel
def t37568 : CertTree := (.dual 5000 [(278,p 0xa94941528e614728839079a3082),(69,p 0xa94941524e612728839069a3082),(556,p 0x5494a038a1082)] [])
theorem t37568_ok : checkTreeNode 11 72 8 [2,0,0,7,1,5,0,4,0,3] [] [] t37568 = true := by
  decide +kernel
def t37567 : CertTree := (.branch false t69343 [(1,t69344),(3,t69345),(6,t69346),(8,t69347)])
theorem t37567_ok : checkTreeNode 11 72 8 [2,0,7,0,1,5,0,4,0,3] [] [] t37567 = true := by
  dsimp only [t37567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69343_ok,t69344_ok,t69345_ok,t69346_ok,t69347_ok]
  decide +kernel
def t37566 : CertTree := (.branch false t69338 [(2,t69339),(3,t69340),(6,t69341),(8,t69342)])
theorem t37566_ok : checkTreeNode 11 72 8 [2,7,0,0,1,5,0,4,0,3] [] [] t37566 = true := by
  dsimp only [t37566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69338_ok,t69339_ok,t69340_ok,t69341_ok,t69342_ok]
  decide +kernel
def t37565 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37565_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,0,4,0,3] [7] [] t37565 = true := by
  decide +kernel
def t17626 : CertTree := (.advance 8 10 t37590)
theorem t17626_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,6,4,3] [] [] t17626 = true := by
  dsimp only [t17626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37590_ok]
  decide +kernel
def t17625 : CertTree := (.advance 8 10 t37589)
theorem t17625_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,6,0,4,3] [] [] t17625 = true := by
  dsimp only [t17625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37589_ok]
  decide +kernel
def t17624 : CertTree := (.conflictDup 4 6 8 10)
theorem t17624_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,0,0,4,3] [] [] t17624 = true := by
  decide +kernel
def t17623 : CertTree := (.conflictDup 3 5 8 10)
theorem t17623_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,0,0,4,3] [] [] t17623 = true := by
  decide +kernel
def t17622 : CertTree := (.advance 8 10 t37588)
theorem t17622_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,0,0,4,3] [] [] t17622 = true := by
  dsimp only [t17622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37588_ok]
  decide +kernel
def t17621 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17621_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,0,4,3] [6] [] t17621 = true := by
  decide +kernel
def t17620 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t17620_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,6,4,5,3] [] [] t17620 = true := by
  decide +kernel
def t17619 : CertTree := (.advance 4 6 t37587)
theorem t17619_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,0,4,5,3] [] [] t17619 = true := by
  dsimp only [t17619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37587_ok]
  decide +kernel
def t17618 : CertTree := (.dual 10000 [(556,p 0x2668c628631058e1882),(555,p 0x2668c628631058a1082),(1111,p 0x1134631458a1082),(2222,p 0x1134631438a1082)] [])
theorem t17618_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,0,4,5,3] [] [] t17618 = true := by
  decide +kernel
def t17617 : CertTree := (.branch false t37582 [(1,t37583),(3,t37584),(5,t37585),(6,t37586)])
theorem t17617_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,0,4,5,3] [] [] t17617 = true := by
  dsimp only [t17617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37582_ok,t37583_ok,t37584_ok,t37585_ok,t37586_ok]
  decide +kernel
def t17616 : CertTree := (.conflictDup 0 2 8 10)
theorem t17616_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,0,4,5,3] [] [] t17616 = true := by
  decide +kernel
def t17615 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17615_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,0,4,5,3] [6] [] t17615 = true := by
  decide +kernel
def t17614 : CertTree := (.conflictDup 6 8 8 10)
theorem t17614_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,4,6,3] [] [] t17614 = true := by
  decide +kernel
def t17613 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t17613_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,5,4,0,3] [] [] t17613 = true := by
  decide +kernel
def t17612 : CertTree := (.advance 3 5 t37581)
theorem t17612_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,5,4,0,3] [] [] t17612 = true := by
  dsimp only [t17612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37581_ok]
  decide +kernel
def t17611 : CertTree := (.branch false t37576 [(1,t37577),(3,t37578),(5,t37579),(8,t37580)])
theorem t17611_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,5,4,0,3] [] [] t17611 = true := by
  dsimp only [t17611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37576_ok,t37577_ok,t37578_ok,t37579_ok,t37580_ok]
  decide +kernel
def t17610 : CertTree := (.branch false t37571 [(2,t37572),(3,t37573),(5,t37574),(8,t37575)])
theorem t17610_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,5,4,0,3] [] [] t17610 = true := by
  dsimp only [t17610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37571_ok,t37572_ok,t37573_ok,t37574_ok,t37575_ok]
  decide +kernel
def t17609 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17609_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,4,0,3] [6] [] t17609 = true := by
  decide +kernel
def t17608 : CertTree := (.branch false t37565 [(1,t37566),(2,t37567),(3,t37568),(6,t37569),(8,t37570)])
theorem t17608_ok : checkTreeNode 11 72 7 [2,0,0,0,1,5,0,4,0,3] [] [] t17608 = true := by
  dsimp only [t17608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37565_ok,t37566_ok,t37567_ok,t37568_ok,t37569_ok,t37570_ok]
  decide +kernel
def t6249 : CertTree := (.branch false t17621 [(1,t17622),(3,t17623),(5,t17624),(6,t17625),(7,t17626)])
theorem t6249_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,0,0,4,3] [] [] t6249 = true := by
  dsimp only [t6249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17621_ok,t17622_ok,t17623_ok,t17624_ok,t17625_ok,t17626_ok]
  decide +kernel
def t6248 : CertTree := (.conflictDup 0 2 8 10)
theorem t6248_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,0,0,4,3] [] [] t6248 = true := by
  decide +kernel
def t6247 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6247_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,0,4,3] [5] [] t6247 = true := by
  decide +kernel
def t6246 : CertTree := (.branch false t17615 [(1,t17616),(2,t17617),(3,t17618),(5,t17619),(6,t17620)])
theorem t6246_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,4,5,3] [] [] t6246 = true := by
  dsimp only [t6246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17615_ok,t17616_ok,t17617_ok,t17618_ok,t17619_ok,t17620_ok]
  decide +kernel
def t6245 : CertTree := (.branch false t17609 [(1,t17610),(2,t17611),(3,t17612),(5,t17613),(8,t17614)])
theorem t6245_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,5,4,0,3] [] [] t6245 = true := by
  dsimp only [t6245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17609_ok,t17610_ok,t17611_ok,t17612_ok,t17613_ok,t17614_ok]
  decide +kernel
def t6244 : CertTree := (.advance 4 6 t17608)
theorem t6244_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,0,4,0,3] [] [] t6244 = true := by
  dsimp only [t6244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17608_ok]
  decide +kernel
end Pure11L72
