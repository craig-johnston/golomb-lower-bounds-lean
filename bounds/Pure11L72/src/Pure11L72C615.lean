import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229832 : CertTree := (.conflictDup 1 4 6 10)
theorem t229832_ok : checkTreeNode 11 72 18 [1,2,8,17,4,12,7,6,9,5] [] [] t229832 = true := by
  decide +kernel
def t229831 : CertTree := (.dual 1 [] [])
theorem t229831_ok : checkTreeNode 11 72 18 [1,2,8,0,4,12,7,6,9,5] [17] [] t229831 = true := by
  decide +kernel
def t228462 : CertTree := (.branch false t229831 [(3,t229832)])
theorem t228462_ok : checkTreeNode 11 72 17 [1,2,8,0,4,12,7,6,9,5] [] [] t228462 = true := by
  dsimp only [t228462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229831_ok,t229832_ok]
  decide +kernel
def t225816 : CertTree := (.advance 4 6 t228462)
theorem t225816_ok : checkTreeNode 11 72 16 [1,2,8,0,4,12,7,6,9,5] [] [] t225816 = true := by
  dsimp only [t225816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228462_ok]
  decide +kernel
def t225815 : CertTree := (.conflictDup 3 5 7 10)
theorem t225815_ok : checkTreeNode 11 72 16 [1,2,7,15,4,12,11,6,8,5] [] [] t225815 = true := by
  decide +kernel
def t225814 : CertTree := (.dual 1 [] [])
theorem t225814_ok : checkTreeNode 11 72 16 [1,2,7,0,4,12,11,6,8,5] [15] [] t225814 = true := by
  decide +kernel
def t220326 : CertTree := (.advance 7 9 t225816)
theorem t220326_ok : checkTreeNode 11 72 15 [1,2,8,0,4,12,7,6,9,5] [] [] t220326 = true := by
  dsimp only [t220326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225816_ok]
  decide +kernel
def t220325 : CertTree := (.branch false t225814 [(3,t225815)])
theorem t220325_ok : checkTreeNode 11 72 15 [1,2,7,0,4,12,11,6,8,5] [] [] t220325 = true := by
  dsimp only [t220325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225814_ok,t225815_ok]
  decide +kernel
def t220324 : CertTree := (.conflictDup 1 6 6 10)
theorem t220324_ok : checkTreeNode 11 72 15 [1,2,7,14,4,8,13,6,11,5] [] [] t220324 = true := by
  decide +kernel
def t220323 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220323_ok : checkTreeNode 11 72 15 [1,2,7,0,4,8,13,6,11,5] [14] [] t220323 = true := by
  decide +kernel
def t220322 : CertTree := (.conflictDup 2 4 6 9)
theorem t220322_ok : checkTreeNode 11 72 15 [1,2,8,14,4,13,6,9,7,5] [] [] t220322 = true := by
  decide +kernel
def t220321 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220321_ok : checkTreeNode 11 72 15 [1,2,8,0,4,13,6,9,7,5] [14] [] t220321 = true := by
  decide +kernel
def t220320 : CertTree := (.conflictDup 0 4 7 10)
theorem t220320_ok : checkTreeNode 11 72 15 [1,2,7,14,4,12,6,11,8,5] [] [] t220320 = true := by
  decide +kernel
def t220319 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220319_ok : checkTreeNode 11 72 15 [1,2,7,0,4,12,6,11,8,5] [14] [] t220319 = true := by
  decide +kernel
def t220318 : CertTree := (.conflictDup 2 5 7 10)
theorem t220318_ok : checkTreeNode 11 72 15 [1,2,7,14,4,11,6,12,8,5] [] [] t220318 = true := by
  decide +kernel
def t220317 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220317_ok : checkTreeNode 11 72 15 [1,2,7,0,4,11,6,12,8,5] [14] [] t220317 = true := by
  decide +kernel
def t207676 : CertTree := (.advance 8 10 t220326)
theorem t207676_ok : checkTreeNode 11 72 14 [1,2,8,0,4,12,7,6,9,5] [] [] t207676 = true := by
  dsimp only [t207676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220326_ok]
  decide +kernel
def t207675 : CertTree := (.conflictDup 1 3 7 9)
theorem t207675_ok : checkTreeNode 11 72 14 [1,2,13,8,4,7,10,6,9,5] [] [] t207675 = true := by
  decide +kernel
def t207674 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207674_ok : checkTreeNode 11 72 14 [1,2,0,8,4,7,10,6,9,5] [13] [] t207674 = true := by
  decide +kernel
def t207673 : CertTree := (.conflictDup 2 4 7 10)
theorem t207673_ok : checkTreeNode 11 72 14 [1,2,13,7,4,8,10,6,9,5] [] [] t207673 = true := by
  decide +kernel
def t207672 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207672_ok : checkTreeNode 11 72 14 [1,2,0,7,4,8,10,6,9,5] [13] [] t207672 = true := by
  decide +kernel
def t207671 : CertTree := (.advance 7 9 t220325)
theorem t207671_ok : checkTreeNode 11 72 14 [1,2,7,0,4,12,11,6,8,5] [] [] t207671 = true := by
  dsimp only [t207671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220325_ok]
  decide +kernel
def t207670 : CertTree := (.branch false t220323 [(3,t220324)])
theorem t207670_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,13,6,11,5] [] [] t207670 = true := by
  dsimp only [t207670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220323_ok,t220324_ok]
  decide +kernel
def t207669 : CertTree := (.conflictDup 1 4 7 10)
theorem t207669_ok : checkTreeNode 11 72 14 [1,2,7,13,4,8,0,6,11,5] [] [] t207669 = true := by
  decide +kernel
def t207668 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t207668_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,0,6,11,5] [13] [] t207668 = true := by
  decide +kernel
def t207667 : CertTree := (.conflictDup 5 7 7 9)
theorem t207667_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,11,6,13,5] [] [] t207667 = true := by
  decide +kernel
def t207666 : CertTree := (.conflictDup 3 5 6 8)
theorem t207666_ok : checkTreeNode 11 72 14 [1,2,7,13,4,8,11,6,0,5] [] [] t207666 = true := by
  decide +kernel
def t207665 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207665_ok : checkTreeNode 11 72 14 [1,2,7,0,4,8,11,6,0,5] [13] [] t207665 = true := by
  decide +kernel
def t207664 : CertTree := (.branch false t220321 [(3,t220322)])
theorem t207664_ok : checkTreeNode 11 72 14 [1,2,8,0,4,13,6,9,7,5] [] [] t207664 = true := by
  dsimp only [t207664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220321_ok,t220322_ok]
  decide +kernel
def t207663 : CertTree := (.conflictDup 2 4 7 10)
theorem t207663_ok : checkTreeNode 11 72 14 [1,2,8,13,4,0,6,9,7,5] [] [] t207663 = true := by
  decide +kernel
def t207662 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t207662_ok : checkTreeNode 11 72 14 [1,2,8,0,4,0,6,9,7,5] [13] [] t207662 = true := by
  decide +kernel
def t207661 : CertTree := (.branch false t220319 [(3,t220320)])
theorem t207661_ok : checkTreeNode 11 72 14 [1,2,7,0,4,12,6,11,8,5] [] [] t207661 = true := by
  dsimp only [t207661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220319_ok,t220320_ok]
  decide +kernel
def t207660 : CertTree := (.branch false t220317 [(3,t220318)])
theorem t207660_ok : checkTreeNode 11 72 14 [1,2,7,0,4,11,6,12,8,5] [] [] t207660 = true := by
  dsimp only [t207660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220317_ok,t220318_ok]
  decide +kernel
def t183411 : CertTree := (.advance 6 8 t207676)
theorem t183411_ok : checkTreeNode 11 72 13 [1,2,8,0,4,12,7,6,9,5] [] [] t183411 = true := by
  dsimp only [t183411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207676_ok]
  decide +kernel
def t183410 : CertTree := (.conflictDup 2 4 7 10)
theorem t183410_ok : checkTreeNode 11 72 13 [1,2,8,12,4,0,7,6,9,5] [] [] t183410 = true := by
  decide +kernel
def t183409 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183409_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,7,6,9,5] [12] [] t183409 = true := by
  decide +kernel
def t183408 : CertTree := (.branch false t207674 [(2,t207675)])
theorem t183408_ok : checkTreeNode 11 72 13 [1,2,0,8,4,7,10,6,9,5] [] [] t183408 = true := by
  dsimp only [t183408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207674_ok,t207675_ok]
  decide +kernel
def t183407 : CertTree := (.branch false t207672 [(2,t207673)])
theorem t183407_ok : checkTreeNode 11 72 13 [1,2,0,7,4,8,10,6,9,5] [] [] t183407 = true := by
  dsimp only [t183407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207672_ok,t207673_ok]
  decide +kernel
def t183406 : CertTree := (.advance 8 10 t207671)
theorem t183406_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,11,6,8,5] [] [] t183406 = true := by
  dsimp only [t183406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207671_ok]
  decide +kernel
def t183405 : CertTree := (.conflictDup 2 4 7 10)
theorem t183405_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,11,6,8,5] [] [] t183405 = true := by
  decide +kernel
def t183404 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183404_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,11,6,8,5] [12] [] t183404 = true := by
  decide +kernel
def t183403 : CertTree := (.conflictDup 4 6 8 10)
theorem t183403_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,8,6,11,5] [] [] t183403 = true := by
  decide +kernel
def t183402 : CertTree := (.conflictDup 3 5 8 10)
theorem t183402_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,8,6,11,5] [] [] t183402 = true := by
  decide +kernel
def t183401 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183401_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,8,6,11,5] [12] [] t183401 = true := by
  decide +kernel
def t183400 : CertTree := (.conflictDup 4 7 7 10)
theorem t183400_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,8,6,12,5] [] [] t183400 = true := by
  decide +kernel
def t183399 : CertTree := (.conflictDup 1 5 5 8)
theorem t183399_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,8,6,0,5] [] [] t183399 = true := by
  decide +kernel
def t183398 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183398_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,8,6,0,5] [12] [] t183398 = true := by
  decide +kernel
def t183397 : CertTree := (.branch false t207668 [(3,t207669),(6,t207670)])
theorem t183397_ok : checkTreeNode 11 72 13 [1,2,7,0,4,8,0,6,11,5] [] [] t183397 = true := by
  dsimp only [t183397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207668_ok,t207669_ok,t207670_ok]
  decide +kernel
def t183396 : CertTree := (.branch false t207665 [(3,t207666),(8,t207667)])
theorem t183396_ok : checkTreeNode 11 72 13 [1,2,7,0,4,8,11,6,0,5] [] [] t183396 = true := by
  dsimp only [t183396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207665_ok,t207666_ok,t207667_ok]
  decide +kernel
def t183395 : CertTree := (.branch false t207662 [(3,t207663),(5,t207664)])
theorem t183395_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,6,9,7,5] [] [] t183395 = true := by
  dsimp only [t183395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207662_ok,t207663_ok,t207664_ok]
  decide +kernel
def t183394 : CertTree := (.conflictDup 4 6 7 9)
theorem t183394_ok : checkTreeNode 11 72 13 [1,2,8,0,4,12,6,7,9,5] [] [] t183394 = true := by
  decide +kernel
def t183393 : CertTree := (.conflictDup 3 5 7 9)
theorem t183393_ok : checkTreeNode 11 72 13 [1,2,8,12,4,0,6,7,9,5] [] [] t183393 = true := by
  decide +kernel
def t183392 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183392_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,6,7,9,5] [12] [] t183392 = true := by
  decide +kernel
def t183391 : CertTree := (.conflictDup 0 4 7 10)
theorem t183391_ok : checkTreeNode 11 72 13 [1,2,12,7,4,10,6,9,8,5] [] [] t183391 = true := by
  decide +kernel
def t183390 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183390_ok : checkTreeNode 11 72 13 [1,2,0,7,4,10,6,9,8,5] [12] [] t183390 = true := by
  decide +kernel
def t183389 : CertTree := (.advance 8 10 t207661)
theorem t183389_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,6,11,8,5] [] [] t183389 = true := by
  dsimp only [t183389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207661_ok]
  decide +kernel
def t183388 : CertTree := (.conflictDup 2 4 7 9)
theorem t183388_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,6,11,8,5] [] [] t183388 = true := by
  decide +kernel
def t183387 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183387_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,6,11,8,5] [12] [] t183387 = true := by
  decide +kernel
def t183386 : CertTree := (.advance 8 10 t207660)
theorem t183386_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,6,12,8,5] [] [] t183386 = true := by
  dsimp only [t183386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207660_ok]
  decide +kernel
def t183385 : CertTree := (.conflictDup 1 4 4 7)
theorem t183385_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,6,0,8,5] [] [] t183385 = true := by
  decide +kernel
def t183384 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t183384_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,6,0,8,5] [12] [] t183384 = true := by
  decide +kernel
def t183383 : CertTree := (.conflictDup 0 5 7 10)
theorem t183383_ok : checkTreeNode 11 72 13 [1,2,7,11,4,0,6,12,8,5] [] [] t183383 = true := by
  decide +kernel
def t183382 : CertTree := (.conflictDup 2 4 5 7)
theorem t183382_ok : checkTreeNode 11 72 13 [1,2,7,11,4,12,6,0,8,5] [] [] t183382 = true := by
  decide +kernel
def t183381 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183381_ok : checkTreeNode 11 72 13 [1,2,7,11,4,0,6,0,8,5] [12] [] t183381 = true := by
  decide +kernel
def t183380 : CertTree := (.conflictDup 4 6 8 10)
theorem t183380_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,6,8,11,5] [] [] t183380 = true := by
  decide +kernel
def t183379 : CertTree := (.conflictDup 3 5 8 10)
theorem t183379_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,6,8,11,5] [] [] t183379 = true := by
  decide +kernel
def t183378 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183378_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,6,8,11,5] [12] [] t183378 = true := by
  decide +kernel
def t183377 : CertTree := (.conflictDup 5 7 8 10)
theorem t183377_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,6,8,12,5] [] [] t183377 = true := by
  decide +kernel
def t183376 : CertTree := (.conflictDup 1 5 5 8)
theorem t183376_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,6,8,0,5] [] [] t183376 = true := by
  decide +kernel
def t183375 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183375_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,6,8,0,5] [12] [] t183375 = true := by
  decide +kernel
def t150819 : CertTree := (.branch false t183409 [(3,t183410),(5,t183411)])
theorem t150819_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,7,6,9,5] [] [] t150819 = true := by
  dsimp only [t150819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183409_ok,t183410_ok,t183411_ok]
  decide +kernel
def t150818 : CertTree := (.advance 3 5 t183408)
theorem t150818_ok : checkTreeNode 11 72 12 [1,2,0,8,4,7,10,6,9,5] [] [] t150818 = true := by
  dsimp only [t150818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183408_ok]
  decide +kernel
def t150817 : CertTree := (.advance 4 6 t183407)
theorem t150817_ok : checkTreeNode 11 72 12 [1,2,0,7,4,8,10,6,9,5] [] [] t150817 = true := by
  dsimp only [t150817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183407_ok]
  decide +kernel
def t150816 : CertTree := (.branch false t183404 [(3,t183405),(5,t183406)])
theorem t150816_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,11,6,8,5] [] [] t150816 = true := by
  dsimp only [t150816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183404_ok,t183405_ok,t183406_ok]
  decide +kernel
def t150815 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t150815_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,0,6,8,5] [] [] t150815 = true := by
  decide +kernel
def t150814 : CertTree := (.dual 4 [(4,p 0x1e318c)] [])
theorem t150814_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,0,6,8,5] [] [] t150814 = true := by
  decide +kernel
def t150813 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t150813_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,0,6,8,5] [11] [] t150813 = true := by
  decide +kernel
def t150812 : CertTree := (.branch false t183401 [(3,t183402),(5,t183403)])
theorem t150812_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,8,6,11,5] [] [] t150812 = true := by
  dsimp only [t150812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183401_ok,t183402_ok,t183403_ok]
  decide +kernel
def t150811 : CertTree := (.branch false t183398 [(3,t183399),(8,t183400)])
theorem t150811_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,8,6,0,5] [] [] t150811 = true := by
  dsimp only [t150811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183398_ok,t183399_ok,t183400_ok]
  decide +kernel
def t150810 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t150810_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,8,6,0,5] [] [] t150810 = true := by
  decide +kernel
def t150809 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t150809_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,8,6,0,5] [11] [] t150809 = true := by
  decide +kernel
def t150808 : CertTree := (.advance 4 6 t183397)
theorem t150808_ok : checkTreeNode 11 72 12 [1,2,7,0,4,8,0,6,11,5] [] [] t150808 = true := by
  dsimp only [t150808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183397_ok]
  decide +kernel
def t150807 : CertTree := (.advance 4 6 t183396)
theorem t150807_ok : checkTreeNode 11 72 12 [1,2,7,0,4,8,11,6,0,5] [] [] t150807 = true := by
  dsimp only [t150807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183396_ok]
  decide +kernel
def t150806 : CertTree := (.dual 10002 [(1667,p 0x2a525044839841ca),(3333,p 0x4a52)] [])
theorem t150806_ok : checkTreeNode 11 72 12 [1,2,7,11,4,8,0,6,0,5] [] [] t150806 = true := by
  decide +kernel
def t150805 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t150805_ok : checkTreeNode 11 72 12 [1,2,7,0,4,8,0,6,0,5] [11] [] t150805 = true := by
  decide +kernel
def t150804 : CertTree := (.advance 8 10 t183395)
theorem t150804_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,6,9,7,5] [] [] t150804 = true := by
  dsimp only [t150804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183395_ok]
  decide +kernel
def t150803 : CertTree := (.branch false t183392 [(3,t183393),(5,t183394)])
theorem t150803_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,6,7,9,5] [] [] t150803 = true := by
  dsimp only [t150803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183392_ok,t183393_ok,t183394_ok]
  decide +kernel
def t150802 : CertTree := (.branch false t183390 [(2,t183391)])
theorem t150802_ok : checkTreeNode 11 72 12 [1,2,0,7,4,10,6,9,8,5] [] [] t150802 = true := by
  dsimp only [t150802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183390_ok,t183391_ok]
  decide +kernel
def t150801 : CertTree := (.branch false t183387 [(3,t183388),(5,t183389)])
theorem t150801_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,6,11,8,5] [] [] t150801 = true := by
  dsimp only [t150801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183387_ok,t183388_ok,t183389_ok]
  decide +kernel
def t150800 : CertTree := (.branch false t183384 [(3,t183385),(7,t183386)])
theorem t150800_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,6,0,8,5] [] [] t150800 = true := by
  dsimp only [t150800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183384_ok,t183385_ok,t183386_ok]
  decide +kernel
def t150799 : CertTree := (.branch false t183381 [(5,t183382),(7,t183383)])
theorem t150799_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,6,0,8,5] [] [] t150799 = true := by
  dsimp only [t150799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183381_ok,t183382_ok,t183383_ok]
  decide +kernel
def t150798 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t150798_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,6,0,8,5] [11] [] t150798 = true := by
  decide +kernel
def t150797 : CertTree := (.branch false t183378 [(3,t183379),(5,t183380)])
theorem t150797_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,6,8,11,5] [] [] t150797 = true := by
  dsimp only [t150797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183378_ok,t183379_ok,t183380_ok]
  decide +kernel
def t150796 : CertTree := (.branch false t183375 [(3,t183376),(8,t183377)])
theorem t150796_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,6,8,0,5] [] [] t150796 = true := by
  dsimp only [t150796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183375_ok,t183376_ok,t183377_ok]
  decide +kernel
def t150795 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t150795_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,6,8,0,5] [] [] t150795 = true := by
  decide +kernel
def t150794 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t150794_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,6,8,0,5] [11] [] t150794 = true := by
  decide +kernel
def t111961 : CertTree := (.conflictDup 4 6 8 10)
theorem t111961_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,7,6,9,5] [] [] t111961 = true := by
  decide +kernel
def t111960 : CertTree := (.conflictDup 1 4 7 10)
theorem t111960_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,7,6,9,5] [] [] t111960 = true := by
  decide +kernel
def t111959 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111959_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,7,6,9,5] [10] [] t111959 = true := by
  decide +kernel
def t111958 : CertTree := (.advance 0 3 t150819)
theorem t111958_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,7,6,9,5] [] [] t111958 = true := by
  dsimp only [t111958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150819_ok]
  decide +kernel
def t111957 : CertTree := (.conflictDup 3 5 7 9)
theorem t111957_ok : checkTreeNode 11 72 11 [1,2,0,10,4,7,9,6,8,5] [] [] t111957 = true := by
  decide +kernel
def t111956 : CertTree := (.conflictDup 0 3 8 10)
theorem t111956_ok : checkTreeNode 11 72 11 [1,2,10,0,4,7,9,6,8,5] [] [] t111956 = true := by
  decide +kernel
def t111955 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111955_ok : checkTreeNode 11 72 11 [1,2,0,0,4,7,9,6,8,5] [10] [] t111955 = true := by
  decide +kernel
def t111954 : CertTree := (.conflictDup 5 7 8 10)
theorem t111954_ok : checkTreeNode 11 72 11 [1,2,0,9,4,7,8,6,10,5] [] [] t111954 = true := by
  decide +kernel
def t111953 : CertTree := (.conflictDup 1 4 5 8)
theorem t111953_ok : checkTreeNode 11 72 11 [1,2,10,9,4,7,8,6,0,5] [] [] t111953 = true := by
  decide +kernel
def t111952 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111952_ok : checkTreeNode 11 72 11 [1,2,0,9,4,7,8,6,0,5] [10] [] t111952 = true := by
  decide +kernel
def t111951 : CertTree := (.advance 4 6 t150818)
theorem t111951_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,10,6,9,5] [] [] t111951 = true := by
  dsimp only [t111951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150818_ok]
  decide +kernel
def t111950 : CertTree := (.conflictDup 1 4 7 10)
theorem t111950_ok : checkTreeNode 11 72 11 [1,2,10,8,4,7,0,6,9,5] [] [] t111950 = true := by
  decide +kernel
def t111949 : CertTree := (.dual 9997 [(833,p 0xa92730939439c834618828c2),(834,p 0x739c18c6)] [])
theorem t111949_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,0,6,9,5] [10] [] t111949 = true := by
  decide +kernel
def t111948 : CertTree := (.conflictDup 6 8 8 10)
theorem t111948_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,9,6,10,5] [] [] t111948 = true := by
  decide +kernel
def t111947 : CertTree := (.conflictDup 2 5 5 8)
theorem t111947_ok : checkTreeNode 11 72 11 [1,2,10,8,4,7,9,6,0,5] [] [] t111947 = true := by
  decide +kernel
def t111946 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111946_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,9,6,0,5] [10] [] t111946 = true := by
  decide +kernel
def t111945 : CertTree := (.conflictDup 5 7 7 10)
theorem t111945_ok : checkTreeNode 11 72 11 [1,2,0,7,4,10,9,6,8,5] [] [] t111945 = true := by
  decide +kernel
def t111944 : CertTree := (.conflictDup 0 3 8 10)
theorem t111944_ok : checkTreeNode 11 72 11 [1,2,10,7,4,0,9,6,8,5] [] [] t111944 = true := by
  decide +kernel
def t111943 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111943_ok : checkTreeNode 11 72 11 [1,2,0,7,4,0,9,6,8,5] [10] [] t111943 = true := by
  decide +kernel
def t111942 : CertTree := (.conflictDup 4 7 7 10)
theorem t111942_ok : checkTreeNode 11 72 11 [1,2,0,7,4,9,8,6,10,5] [] [] t111942 = true := by
  decide +kernel
def t111941 : CertTree := (.conflictDup 1 5 5 8)
theorem t111941_ok : checkTreeNode 11 72 11 [1,2,10,7,4,9,8,6,0,5] [] [] t111941 = true := by
  decide +kernel
def t111940 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111940_ok : checkTreeNode 11 72 11 [1,2,0,7,4,9,8,6,0,5] [10] [] t111940 = true := by
  decide +kernel
def t111939 : CertTree := (.advance 3 5 t150817)
theorem t111939_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,10,6,9,5] [] [] t111939 = true := by
  dsimp only [t111939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150817_ok]
  decide +kernel
def t111938 : CertTree := (.conflictDup 0 4 7 10)
theorem t111938_ok : checkTreeNode 11 72 11 [1,2,10,7,4,8,0,6,9,5] [] [] t111938 = true := by
  decide +kernel
def t111937 : CertTree := (.dual 9997 [(833,p 0xa92730939439c834618828c2),(834,p 0x739c18c6)] [])
theorem t111937_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,0,6,9,5] [10] [] t111937 = true := by
  decide +kernel
def t111936 : CertTree := (.conflictDup 6 8 8 10)
theorem t111936_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,9,6,10,5] [] [] t111936 = true := by
  decide +kernel
def t111935 : CertTree := (.conflictDup 1 5 5 8)
theorem t111935_ok : checkTreeNode 11 72 11 [1,2,10,7,4,8,9,6,0,5] [] [] t111935 = true := by
  decide +kernel
def t111934 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111934_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,9,6,0,5] [10] [] t111934 = true := by
  decide +kernel
def t111933 : CertTree := (.branch false t150813 [(3,t150814),(5,t150815),(6,t150816)])
theorem t111933_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,0,6,8,5] [] [] t111933 = true := by
  dsimp only [t111933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150813_ok,t150814_ok,t150815_ok,t150816_ok]
  decide +kernel
def t111932 : CertTree := (.branch false t150809 [(3,t150810),(5,t150811),(8,t150812)])
theorem t111932_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,8,6,0,5] [] [] t111932 = true := by
  dsimp only [t111932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150809_ok,t150810_ok,t150811_ok,t150812_ok]
  decide +kernel
def t111931 : CertTree := (.branch false t150805 [(3,t150806),(6,t150807),(8,t150808)])
theorem t111931_ok : checkTreeNode 11 72 11 [1,2,7,0,4,8,0,6,0,5] [] [] t111931 = true := by
  dsimp only [t111931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150805_ok,t150806_ok,t150807_ok,t150808_ok]
  decide +kernel
def t111930 : CertTree := (.conflictDup 4 7 7 10)
theorem t111930_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,6,8,7,5] [] [] t111930 = true := by
  decide +kernel
def t111929 : CertTree := (.conflictDup 1 3 8 10)
theorem t111929_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,6,8,7,5] [] [] t111929 = true := by
  decide +kernel
def t111928 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111928_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,6,8,7,5] [10] [] t111928 = true := by
  decide +kernel
def t111927 : CertTree := (.advance 0 3 t150804)
theorem t111927_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,6,9,7,5] [] [] t111927 = true := by
  dsimp only [t111927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150804_ok]
  decide +kernel
def t111926 : CertTree := (.conflictDup 4 6 8 10)
theorem t111926_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,6,7,9,5] [] [] t111926 = true := by
  decide +kernel
def t111925 : CertTree := (.conflictDup 0 4 7 10)
theorem t111925_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,6,7,9,5] [] [] t111925 = true := by
  decide +kernel
def t111924 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111924_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,6,7,9,5] [10] [] t111924 = true := by
  decide +kernel
def t111923 : CertTree := (.advance 0 3 t150803)
theorem t111923_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,6,7,9,5] [] [] t111923 = true := by
  dsimp only [t111923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150803_ok]
  decide +kernel
def t111922 : CertTree := (.conflictDup 3 6 7 9)
theorem t111922_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,6,10,9,5] [] [] t111922 = true := by
  decide +kernel
def t111921 : CertTree := (.conflictDup 0 3 5 7)
theorem t111921_ok : checkTreeNode 11 72 11 [1,2,10,8,4,7,6,0,9,5] [] [] t111921 = true := by
  decide +kernel
def t111920 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111920_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,6,0,9,5] [10] [] t111920 = true := by
  decide +kernel
def t111919 : CertTree := (.conflictDup 6 8 8 10)
theorem t111919_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,6,9,10,5] [] [] t111919 = true := by
  decide +kernel
def t111918 : CertTree := (.conflictDup 2 5 5 8)
theorem t111918_ok : checkTreeNode 11 72 11 [1,2,10,8,4,7,6,9,0,5] [] [] t111918 = true := by
  decide +kernel
def t111917 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111917_ok : checkTreeNode 11 72 11 [1,2,0,8,4,7,6,9,0,5] [10] [] t111917 = true := by
  decide +kernel
def t111916 : CertTree := (.advance 3 5 t150802)
theorem t111916_ok : checkTreeNode 11 72 11 [1,2,0,7,4,10,6,9,8,5] [] [] t111916 = true := by
  dsimp only [t111916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150802_ok]
  decide +kernel
def t111915 : CertTree := (.conflictDup 0 3 8 10)
theorem t111915_ok : checkTreeNode 11 72 11 [1,2,10,7,4,0,6,9,8,5] [] [] t111915 = true := by
  decide +kernel
def t111914 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111914_ok : checkTreeNode 11 72 11 [1,2,0,7,4,0,6,9,8,5] [10] [] t111914 = true := by
  decide +kernel
def t111913 : CertTree := (.conflictDup 5 7 8 10)
theorem t111913_ok : checkTreeNode 11 72 11 [1,2,0,7,4,9,6,8,10,5] [] [] t111913 = true := by
  decide +kernel
def t111912 : CertTree := (.conflictDup 1 5 5 8)
theorem t111912_ok : checkTreeNode 11 72 11 [1,2,10,7,4,9,6,8,0,5] [] [] t111912 = true := by
  decide +kernel
def t111911 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111911_ok : checkTreeNode 11 72 11 [1,2,0,7,4,9,6,8,0,5] [10] [] t111911 = true := by
  decide +kernel
def t111910 : CertTree := (.conflictDup 6 8 8 10)
theorem t111910_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,6,9,10,5] [] [] t111910 = true := by
  decide +kernel
def t111909 : CertTree := (.conflictDup 1 5 5 8)
theorem t111909_ok : checkTreeNode 11 72 11 [1,2,10,7,4,8,6,9,0,5] [] [] t111909 = true := by
  decide +kernel
def t111908 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111908_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,6,9,0,5] [10] [] t111908 = true := by
  decide +kernel
def t111907 : CertTree := (.branch false t150798 [(3,t150799),(5,t150800),(7,t150801)])
theorem t111907_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,6,0,8,5] [] [] t111907 = true := by
  dsimp only [t111907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150798_ok,t150799_ok,t150800_ok,t150801_ok]
  decide +kernel
def t111906 : CertTree := (.branch false t150794 [(3,t150795),(5,t150796),(8,t150797)])
theorem t111906_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,6,8,0,5] [] [] t111906 = true := by
  dsimp only [t111906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150794_ok,t150795_ok,t150796_ok,t150797_ok]
  decide +kernel
def t72504 : CertTree := (.conflictDup 4 6 7 9)
theorem t72504_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,8,6,7,5] [] [] t72504 = true := by
  decide +kernel
def t72503 : CertTree := (.conflictDup 3 5 7 9)
theorem t72503_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,8,6,7,5] [] [] t72503 = true := by
  decide +kernel
def t72502 : CertTree := (.conflictDup 0 3 8 10)
theorem t72502_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,8,6,7,5] [] [] t72502 = true := by
  decide +kernel
def t72501 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72501_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,8,6,7,5] [9] [] t72501 = true := by
  decide +kernel
def t72500 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t72500_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,9,6,7,5] [] [] t72500 = true := by
  decide +kernel
def t72499 : CertTree := (.conflictDup 4 6 7 9)
theorem t72499_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,0,6,7,5] [] [] t72499 = true := by
  decide +kernel
def t72498 : CertTree := (.conflictDup 3 5 7 9)
theorem t72498_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,0,6,7,5] [] [] t72498 = true := by
  decide +kernel
def t72497 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t72497_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,0,6,7,5] [9] [] t72497 = true := by
  decide +kernel
def t72496 : CertTree := (.conflictDup 5 7 7 9)
theorem t72496_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,7,6,9,5] [] [] t72496 = true := by
  decide +kernel
def t72495 : CertTree := (.conflictDup 3 5 6 8)
theorem t72495_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,7,6,0,5] [] [] t72495 = true := by
  decide +kernel
def t72494 : CertTree := (.conflictDup 0 3 4 6)
theorem t72494_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,7,6,0,5] [] [] t72494 = true := by
  decide +kernel
def t72493 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72493_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,7,6,0,5] [9] [] t72493 = true := by
  decide +kernel
def t72492 : CertTree := (.branch false t111959 [(2,t111960),(5,t111961)])
theorem t72492_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,6,9,5] [] [] t72492 = true := by
  dsimp only [t72492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111959_ok,t111960_ok,t111961_ok]
  decide +kernel
def t72491 : CertTree := (.conflictDup 4 6 6 8)
theorem t72491_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,7,6,0,5] [] [] t72491 = true := by
  decide +kernel
def t72490 : CertTree := (.conflictDup 0 3 3 5)
theorem t72490_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,7,6,0,5] [] [] t72490 = true := by
  decide +kernel
def t72489 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72489_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,6,0,5] [9] [] t72489 = true := by
  decide +kernel
def t72488 : CertTree := (.advance 1 3 t111958)
theorem t72488_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,7,6,9,5] [] [] t72488 = true := by
  dsimp only [t72488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111958_ok]
  decide +kernel
def t72487 : CertTree := (.conflictDup 4 6 6 8)
theorem t72487_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,7,6,0,5] [] [] t72487 = true := by
  decide +kernel
def t72486 : CertTree := (.conflictDup 3 5 6 8)
theorem t72486_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,7,6,0,5] [] [] t72486 = true := by
  decide +kernel
def t72485 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t72485_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,7,6,0,5] [9] [] t72485 = true := by
  decide +kernel
def t72484 : CertTree := (.branch false t111955 [(2,t111956),(3,t111957)])
theorem t72484_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,9,6,8,5] [] [] t72484 = true := by
  dsimp only [t72484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111955_ok,t111956_ok,t111957_ok]
  decide +kernel
def t72483 : CertTree := (.conflictDup 3 5 8 10)
theorem t72483_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,0,6,8,5] [] [] t72483 = true := by
  decide +kernel
def t72482 : CertTree := (.conflictDup 1 3 4 6)
theorem t72482_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,0,6,8,5] [] [] t72482 = true := by
  decide +kernel
def t72481 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t72481_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,0,6,8,5] [9] [] t72481 = true := by
  decide +kernel
def t72480 : CertTree := (.conflictDup 6 8 8 10)
theorem t72480_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,8,6,9,5] [] [] t72480 = true := by
  decide +kernel
def t72479 : CertTree := (.branch false t111952 [(2,t111953),(8,t111954)])
theorem t72479_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,8,6,0,5] [] [] t72479 = true := by
  dsimp only [t72479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111952_ok,t111953_ok,t111954_ok]
  decide +kernel
def t72478 : CertTree := (.conflictDup 1 3 4 6)
theorem t72478_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,8,6,0,5] [] [] t72478 = true := by
  decide +kernel
def t72477 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72477_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,8,6,0,5] [9] [] t72477 = true := by
  decide +kernel
def t72476 : CertTree := (.branch false t111949 [(2,t111950),(6,t111951)])
theorem t72476_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,0,6,9,5] [] [] t72476 = true := by
  dsimp only [t72476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111949_ok,t111950_ok,t111951_ok]
  decide +kernel
def t72475 : CertTree := (.branch false t111946 [(2,t111947),(8,t111948)])
theorem t72475_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,9,6,0,5] [] [] t72475 = true := by
  dsimp only [t72475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111946_ok,t111947_ok,t111948_ok]
  decide +kernel
def t72474 : CertTree := (.conflictDup 1 3 4 6)
theorem t72474_ok : checkTreeNode 11 72 10 [1,2,9,8,4,7,0,6,0,5] [] [] t72474 = true := by
  decide +kernel
def t72473 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72473_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,0,6,0,5] [9] [] t72473 = true := by
  decide +kernel
def t72472 : CertTree := (.branch false t111943 [(2,t111944),(5,t111945)])
theorem t72472_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,9,6,8,5] [] [] t72472 = true := by
  dsimp only [t72472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111943_ok,t111944_ok,t111945_ok]
  decide +kernel
def t72471 : CertTree := (.conflictDup 4 6 8 10)
theorem t72471_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,0,6,8,5] [] [] t72471 = true := by
  decide +kernel
def t72470 : CertTree := (.conflictDup 0 4 7 10)
theorem t72470_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,0,6,8,5] [] [] t72470 = true := by
  decide +kernel
def t72469 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t72469_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,0,6,8,5] [9] [] t72469 = true := by
  decide +kernel
def t72468 : CertTree := (.conflictDup 6 8 8 10)
theorem t72468_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,8,6,9,5] [] [] t72468 = true := by
  decide +kernel
def t72467 : CertTree := (.branch false t111940 [(2,t111941),(8,t111942)])
theorem t72467_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,8,6,0,5] [] [] t72467 = true := by
  dsimp only [t72467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111940_ok,t111941_ok,t111942_ok]
  decide +kernel
def t72466 : CertTree := (.conflictDup 1 3 3 5)
theorem t72466_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,8,6,0,5] [] [] t72466 = true := by
  decide +kernel
def t72465 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72465_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,8,6,0,5] [9] [] t72465 = true := by
  decide +kernel
def t72464 : CertTree := (.branch false t111937 [(2,t111938),(6,t111939)])
theorem t72464_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,0,6,9,5] [] [] t72464 = true := by
  dsimp only [t72464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111937_ok,t111938_ok,t111939_ok]
  decide +kernel
def t72463 : CertTree := (.branch false t111934 [(2,t111935),(8,t111936)])
theorem t72463_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,9,6,0,5] [] [] t72463 = true := by
  dsimp only [t72463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111934_ok,t111935_ok,t111936_ok]
  decide +kernel
def t72462 : CertTree := (.conflictDup 0 3 4 6)
theorem t72462_ok : checkTreeNode 11 72 10 [1,2,9,7,4,8,0,6,0,5] [] [] t72462 = true := by
  decide +kernel
def t72461 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72461_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,0,6,0,5] [9] [] t72461 = true := by
  decide +kernel
def t72460 : CertTree := (.advance 0 3 t111933)
theorem t72460_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,0,6,8,5] [] [] t72460 = true := by
  dsimp only [t72460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111933_ok]
  decide +kernel
def t72459 : CertTree := (.advance 0 3 t111932)
theorem t72459_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,8,6,0,5] [] [] t72459 = true := by
  dsimp only [t72459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111932_ok]
  decide +kernel
def t72458 : CertTree := (.advance 0 3 t111931)
theorem t72458_ok : checkTreeNode 11 72 10 [1,2,7,0,4,8,0,6,0,5] [] [] t72458 = true := by
  dsimp only [t72458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111931_ok]
  decide +kernel
def t72457 : CertTree := (.conflictDup 5 7 7 9)
theorem t72457_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,6,8,7,5] [] [] t72457 = true := by
  decide +kernel
def t72456 : CertTree := (.branch false t111928 [(2,t111929),(5,t111930)])
theorem t72456_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,6,8,7,5] [] [] t72456 = true := by
  dsimp only [t72456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111928_ok,t111929_ok,t111930_ok]
  decide +kernel
def t72455 : CertTree := (.conflictDup 0 3 8 10)
theorem t72455_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,6,8,7,5] [] [] t72455 = true := by
  decide +kernel
def t72454 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72454_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,6,8,7,5] [9] [] t72454 = true := by
  decide +kernel
def t72453 : CertTree := (.advance 1 3 t111927)
theorem t72453_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,6,9,7,5] [] [] t72453 = true := by
  dsimp only [t72453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111927_ok]
  decide +kernel
def t72452 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t72452_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,6,0,7,5] [] [] t72452 = true := by
  decide +kernel
def t72451 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t72451_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,6,0,7,5] [] [] t72451 = true := by
  decide +kernel
def t72450 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t72450_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,6,0,7,5] [9] [] t72450 = true := by
  decide +kernel
def t72449 : CertTree := (.conflictDup 5 7 8 10)
theorem t72449_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,6,7,9,5] [] [] t72449 = true := by
  decide +kernel
def t72448 : CertTree := (.conflictDup 3 5 6 8)
theorem t72448_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,6,7,0,5] [] [] t72448 = true := by
  decide +kernel
def t72447 : CertTree := (.conflictDup 0 3 4 6)
theorem t72447_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,6,7,0,5] [] [] t72447 = true := by
  decide +kernel
def t72446 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72446_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,6,7,0,5] [9] [] t72446 = true := by
  decide +kernel
def t72445 : CertTree := (.branch false t111924 [(2,t111925),(5,t111926)])
theorem t72445_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,6,7,9,5] [] [] t72445 = true := by
  dsimp only [t72445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111924_ok,t111925_ok,t111926_ok]
  decide +kernel
def t72444 : CertTree := (.conflictDup 4 6 6 8)
theorem t72444_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,6,7,0,5] [] [] t72444 = true := by
  decide +kernel
def t72443 : CertTree := (.conflictDup 0 3 3 5)
theorem t72443_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,6,7,0,5] [] [] t72443 = true := by
  decide +kernel
def t72442 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72442_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,6,7,0,5] [9] [] t72442 = true := by
  decide +kernel
def t72441 : CertTree := (.advance 1 3 t111923)
theorem t72441_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,6,7,9,5] [] [] t72441 = true := by
  dsimp only [t72441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111923_ok]
  decide +kernel
def t72440 : CertTree := (.conflictDup 4 6 6 8)
theorem t72440_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,6,7,0,5] [] [] t72440 = true := by
  decide +kernel
def t72439 : CertTree := (.conflictDup 3 5 6 8)
theorem t72439_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,6,7,0,5] [] [] t72439 = true := by
  decide +kernel
def t72438 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t72438_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,6,7,0,5] [9] [] t72438 = true := by
  decide +kernel
def t72437 : CertTree := (.conflictDup 6 8 8 10)
theorem t72437_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,6,8,9,5] [] [] t72437 = true := by
  decide +kernel
def t72436 : CertTree := (.conflictDup 3 5 5 7)
theorem t72436_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,6,8,0,5] [] [] t72436 = true := by
  decide +kernel
def t72435 : CertTree := (.conflictDup 1 3 4 6)
theorem t72435_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,6,8,0,5] [] [] t72435 = true := by
  decide +kernel
def t72434 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72434_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,6,8,0,5] [9] [] t72434 = true := by
  decide +kernel
def t72433 : CertTree := (.branch false t111920 [(2,t111921),(7,t111922)])
theorem t72433_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,6,0,9,5] [] [] t72433 = true := by
  dsimp only [t72433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111920_ok,t111921_ok,t111922_ok]
  decide +kernel
def t72432 : CertTree := (.branch false t111917 [(2,t111918),(8,t111919)])
theorem t72432_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,6,9,0,5] [] [] t72432 = true := by
  dsimp only [t72432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111917_ok,t111918_ok,t111919_ok]
  decide +kernel
def t72431 : CertTree := (.conflictDup 2 4 4 7)
theorem t72431_ok : checkTreeNode 11 72 10 [1,2,9,8,4,7,6,0,0,5] [] [] t72431 = true := by
  decide +kernel
def t72430 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72430_ok : checkTreeNode 11 72 10 [1,2,0,8,4,7,6,0,0,5] [9] [] t72430 = true := by
  decide +kernel
def t72429 : CertTree := (.branch false t111914 [(2,t111915),(5,t111916)])
theorem t72429_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,9,8,5] [] [] t72429 = true := by
  dsimp only [t72429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111914_ok,t111915_ok,t111916_ok]
  decide +kernel
def t72428 : CertTree := (.conflictDup 4 6 8 10)
theorem t72428_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,6,0,8,5] [] [] t72428 = true := by
  decide +kernel
def t72427 : CertTree := (.conflictDup 1 3 3 5)
theorem t72427_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,6,0,8,5] [] [] t72427 = true := by
  decide +kernel
def t72426 : CertTree := (.dual 10003 [(714,p 0x2a520e44831439882c518818c2),(715,p 0x2a520e3c731439882c518818c2)] [])
theorem t72426_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,0,8,5] [9] [] t72426 = true := by
  decide +kernel
def t72425 : CertTree := (.conflictDup 6 8 8 10)
theorem t72425_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,8,9,5] [] [] t72425 = true := by
  decide +kernel
def t72424 : CertTree := (.branch false t111911 [(2,t111912),(8,t111913)])
theorem t72424_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,6,8,0,5] [] [] t72424 = true := by
  dsimp only [t72424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111911_ok,t111912_ok,t111913_ok]
  decide +kernel
def t72423 : CertTree := (.conflictDup 1 3 3 5)
theorem t72423_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,6,8,0,5] [] [] t72423 = true := by
  decide +kernel
def t72422 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72422_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,8,0,5] [9] [] t72422 = true := by
  decide +kernel
def t72421 : CertTree := (.conflictDup 5 7 8 10)
theorem t72421_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,6,0,9,5] [] [] t72421 = true := by
  decide +kernel
def t72420 : CertTree := (.branch false t111908 [(2,t111909),(8,t111910)])
theorem t72420_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,6,9,0,5] [] [] t72420 = true := by
  dsimp only [t72420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111908_ok,t111909_ok,t111910_ok]
  decide +kernel
def t72419 : CertTree := (.conflictDup 1 4 4 7)
theorem t72419_ok : checkTreeNode 11 72 10 [1,2,9,7,4,8,6,0,0,5] [] [] t72419 = true := by
  decide +kernel
def t72418 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72418_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,6,0,0,5] [9] [] t72418 = true := by
  decide +kernel
def t72417 : CertTree := (.advance 0 3 t111907)
theorem t72417_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,6,0,8,5] [] [] t72417 = true := by
  dsimp only [t72417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111907_ok]
  decide +kernel
def t72416 : CertTree := (.advance 0 3 t111906)
theorem t72416_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,6,8,0,5] [] [] t72416 = true := by
  dsimp only [t72416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111906_ok]
  decide +kernel
def t40220 : CertTree := (.branch false t72501 [(2,t72502),(3,t72503),(5,t72504)])
theorem t40220_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,8,6,7,5] [] [] t40220 = true := by
  dsimp only [t40220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72501_ok,t72502_ok,t72503_ok,t72504_ok]
  decide +kernel
def t40219 : CertTree := (.conflictDup 4 6 8 10)
theorem t40219_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,0,6,7,5] [] [] t40219 = true := by
  decide +kernel
def t40218 : CertTree := (.conflictDup 3 5 8 10)
theorem t40218_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,0,6,7,5] [] [] t40218 = true := by
  decide +kernel
def t40217 : CertTree := (.branch false t72497 [(3,t72498),(5,t72499),(6,t72500)])
theorem t40217_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,0,6,7,5] [] [] t40217 = true := by
  dsimp only [t40217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72497_ok,t72498_ok,t72499_ok,t72500_ok]
  decide +kernel
def t40216 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40216_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,0,6,7,5] [8] [] t40216 = true := by
  decide +kernel
def t40215 : CertTree := (.conflictDup 6 8 8 10)
theorem t40215_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,6,8,5] [] [] t40215 = true := by
  decide +kernel
def t40214 : CertTree := (.branch false t72493 [(2,t72494),(3,t72495),(8,t72496)])
theorem t40214_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,7,6,0,5] [] [] t40214 = true := by
  dsimp only [t40214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72493_ok,t72494_ok,t72495_ok,t72496_ok]
  decide +kernel
def t40213 : CertTree := (.branch false t72489 [(2,t72490),(5,t72491),(8,t72492)])
theorem t40213_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,7,6,0,5] [] [] t40213 = true := by
  dsimp only [t40213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72489_ok,t72490_ok,t72491_ok,t72492_ok]
  decide +kernel
def t40212 : CertTree := (.branch false t72485 [(3,t72486),(5,t72487),(8,t72488)])
theorem t40212_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,7,6,0,5] [] [] t40212 = true := by
  dsimp only [t40212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72485_ok,t72486_ok,t72487_ok,t72488_ok]
  decide +kernel
def t40211 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40211_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,6,0,5] [8] [] t40211 = true := by
  decide +kernel
def t40210 : CertTree := (.branch false t72481 [(2,t72482),(3,t72483),(6,t72484)])
theorem t40210_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,0,6,8,5] [] [] t40210 = true := by
  dsimp only [t40210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72481_ok,t72482_ok,t72483_ok,t72484_ok]
  decide +kernel
def t40209 : CertTree := (.branch false t72477 [(2,t72478),(3,t72479),(8,t72480)])
theorem t40209_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,8,6,0,5] [] [] t40209 = true := by
  dsimp only [t40209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72477_ok,t72478_ok,t72479_ok,t72480_ok]
  decide +kernel
def t40208 : CertTree := (.branch false t72473 [(2,t72474),(6,t72475),(8,t72476)])
theorem t40208_ok : checkTreeNode 11 72 9 [1,2,0,8,4,7,0,6,0,5] [] [] t40208 = true := by
  dsimp only [t40208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72473_ok,t72474_ok,t72475_ok,t72476_ok]
  decide +kernel
def t40207 : CertTree := (.conflictDup 0 3 4 6)
theorem t40207_ok : checkTreeNode 11 72 9 [1,2,8,0,4,7,0,6,0,5] [] [] t40207 = true := by
  decide +kernel
def t40206 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40206_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,0,6,0,5] [8] [] t40206 = true := by
  decide +kernel
def t40205 : CertTree := (.branch false t72469 [(2,t72470),(5,t72471),(6,t72472)])
theorem t40205_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,0,6,8,5] [] [] t40205 = true := by
  dsimp only [t40205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72469_ok,t72470_ok,t72471_ok,t72472_ok]
  decide +kernel
def t40204 : CertTree := (.branch false t72465 [(2,t72466),(5,t72467),(8,t72468)])
theorem t40204_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,8,6,0,5] [] [] t40204 = true := by
  dsimp only [t40204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72465_ok,t72466_ok,t72467_ok,t72468_ok]
  decide +kernel
def t40203 : CertTree := (.branch false t72461 [(2,t72462),(6,t72463),(8,t72464)])
theorem t40203_ok : checkTreeNode 11 72 9 [1,2,0,7,4,8,0,6,0,5] [] [] t40203 = true := by
  dsimp only [t40203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72461_ok,t72462_ok,t72463_ok,t72464_ok]
  decide +kernel
def t40202 : CertTree := (.conflictDup 0 3 3 5)
theorem t40202_ok : checkTreeNode 11 72 9 [1,2,8,7,4,0,0,6,0,5] [] [] t40202 = true := by
  decide +kernel
def t40201 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t40201_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,0,6,0,5] [8] [] t40201 = true := by
  decide +kernel
def t40200 : CertTree := (.advance 1 3 t72460)
theorem t40200_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,0,6,8,5] [] [] t40200 = true := by
  dsimp only [t40200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72460_ok]
  decide +kernel
def t40199 : CertTree := (.advance 1 3 t72459)
theorem t40199_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,8,6,0,5] [] [] t40199 = true := by
  dsimp only [t40199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72459_ok]
  decide +kernel
def t40198 : CertTree := (.advance 1 3 t72458)
theorem t40198_ok : checkTreeNode 11 72 9 [1,2,7,0,4,8,0,6,0,5] [] [] t40198 = true := by
  dsimp only [t40198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72458_ok]
  decide +kernel
def t40197 : CertTree := (.dual 10001 [(667,p 0x1529282a89062873103186),(333,p 0x1529282a78e62863103186),(1000,p 0x54a4a089a318a)] [])
theorem t40197_ok : checkTreeNode 11 72 9 [1,2,7,8,4,0,0,6,0,5] [] [] t40197 = true := by
  decide +kernel
def t40196 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t40196_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,0,6,0,5] [8] [] t40196 = true := by
  decide +kernel
def t40195 : CertTree := (.branch false t72454 [(2,t72455),(3,t72456),(5,t72457)])
theorem t40195_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,8,7,5] [] [] t40195 = true := by
  dsimp only [t40195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72454_ok,t72455_ok,t72456_ok,t72457_ok]
  decide +kernel
def t40194 : CertTree := (.conflictDup 4 6 8 10)
theorem t40194_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,6,0,7,5] [] [] t40194 = true := by
  decide +kernel
def t40193 : CertTree := (.conflictDup 3 5 8 10)
theorem t40193_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,6,0,7,5] [] [] t40193 = true := by
  decide +kernel
def t40192 : CertTree := (.branch false t72450 [(3,t72451),(5,t72452),(7,t72453)])
theorem t40192_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,6,0,7,5] [] [] t40192 = true := by
  dsimp only [t40192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72450_ok,t72451_ok,t72452_ok,t72453_ok]
  decide +kernel
def t40191 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] [])
theorem t40191_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,0,7,5] [8] [] t40191 = true := by
  decide +kernel
def t40190 : CertTree := (.conflictDup 6 8 8 10)
theorem t40190_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,7,8,5] [] [] t40190 = true := by
  decide +kernel
def t40189 : CertTree := (.branch false t72446 [(2,t72447),(3,t72448),(8,t72449)])
theorem t40189_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,6,7,0,5] [] [] t40189 = true := by
  dsimp only [t40189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72446_ok,t72447_ok,t72448_ok,t72449_ok]
  decide +kernel
def t40188 : CertTree := (.branch false t72442 [(2,t72443),(5,t72444),(8,t72445)])
theorem t40188_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,6,7,0,5] [] [] t40188 = true := by
  dsimp only [t40188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72442_ok,t72443_ok,t72444_ok,t72445_ok]
  decide +kernel
def t40187 : CertTree := (.branch false t72438 [(3,t72439),(5,t72440),(8,t72441)])
theorem t40187_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,6,7,0,5] [] [] t40187 = true := by
  dsimp only [t40187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72438_ok,t72439_ok,t72440_ok,t72441_ok]
  decide +kernel
def t40186 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40186_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,7,0,5] [8] [] t40186 = true := by
  decide +kernel
def t40185 : CertTree := (.conflictDup 5 7 8 10)
theorem t40185_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,6,0,8,5] [] [] t40185 = true := by
  decide +kernel
def t40184 : CertTree := (.branch false t72434 [(2,t72435),(3,t72436),(8,t72437)])
theorem t40184_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,6,8,0,5] [] [] t40184 = true := by
  dsimp only [t40184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72434_ok,t72435_ok,t72436_ok,t72437_ok]
  decide +kernel
def t40183 : CertTree := (.branch false t72430 [(2,t72431),(7,t72432),(8,t72433)])
theorem t40183_ok : checkTreeNode 11 72 9 [1,2,0,8,4,7,6,0,0,5] [] [] t40183 = true := by
  dsimp only [t40183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72430_ok,t72431_ok,t72432_ok,t72433_ok]
  decide +kernel
def t40182 : CertTree := (.conflictDup 0 3 4 6)
theorem t40182_ok : checkTreeNode 11 72 9 [1,2,8,0,4,7,6,0,0,5] [] [] t40182 = true := by
  decide +kernel
def t40181 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40181_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,6,0,0,5] [8] [] t40181 = true := by
  decide +kernel
def t40180 : CertTree := (.branch false t72426 [(2,t72427),(5,t72428),(7,t72429)])
theorem t40180_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,6,0,8,5] [] [] t40180 = true := by
  dsimp only [t40180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72426_ok,t72427_ok,t72428_ok,t72429_ok]
  decide +kernel
def t40179 : CertTree := (.branch false t72422 [(2,t72423),(5,t72424),(8,t72425)])
theorem t40179_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,6,8,0,5] [] [] t40179 = true := by
  dsimp only [t40179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72422_ok,t72423_ok,t72424_ok,t72425_ok]
  decide +kernel
def t40178 : CertTree := (.branch false t72418 [(2,t72419),(7,t72420),(8,t72421)])
theorem t40178_ok : checkTreeNode 11 72 9 [1,2,0,7,4,8,6,0,0,5] [] [] t40178 = true := by
  dsimp only [t40178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72418_ok,t72419_ok,t72420_ok,t72421_ok]
  decide +kernel
def t40177 : CertTree := (.conflictDup 0 3 3 5)
theorem t40177_ok : checkTreeNode 11 72 9 [1,2,8,7,4,0,6,0,0,5] [] [] t40177 = true := by
  decide +kernel
def t40176 : CertTree := (.dual 10000 [(1111,p 0xaaa520e44831439882c518828c2),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t40176_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,6,0,0,5] [8] [] t40176 = true := by
  decide +kernel
def t40175 : CertTree := (.advance 1 3 t72417)
theorem t40175_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,6,0,8,5] [] [] t40175 = true := by
  dsimp only [t40175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72417_ok]
  decide +kernel
def t40174 : CertTree := (.advance 1 3 t72416)
theorem t40174_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,6,8,0,5] [] [] t40174 = true := by
  dsimp only [t40174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72416_ok]
  decide +kernel
def t40173 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t40173_ok : checkTreeNode 11 72 9 [1,2,7,0,4,8,6,0,0,5] [] [] t40173 = true := by
  decide +kernel
def t40172 : CertTree := (.dual 8 [(1,p 0xaaa520e4473143188),(1,p 0x548420398c)] [])
theorem t40172_ok : checkTreeNode 11 72 9 [1,2,7,8,4,0,6,0,0,5] [] [] t40172 = true := by
  decide +kernel
def t40171 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t40171_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,6,0,0,5] [8] [] t40171 = true := by
  decide +kernel
def t19331 : CertTree := (.branch false t40216 [(2,t40217),(3,t40218),(5,t40219),(6,t40220)])
theorem t19331_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,6,7,5] [] [] t19331 = true := by
  dsimp only [t19331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40216_ok,t40217_ok,t40218_ok,t40219_ok,t40220_ok]
  decide +kernel
def t19330 : CertTree := (.branch false t40211 [(2,t40212),(3,t40213),(5,t40214),(8,t40215)])
theorem t19330_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,7,6,0,5] [] [] t19330 = true := by
  dsimp only [t19330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40211_ok,t40212_ok,t40213_ok,t40214_ok,t40215_ok]
  decide +kernel
def t19329 : CertTree := (.branch false t40206 [(2,t40207),(3,t40208),(6,t40209),(8,t40210)])
theorem t19329_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,0,6,0,5] [] [] t19329 = true := by
  dsimp only [t19329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40206_ok,t40207_ok,t40208_ok,t40209_ok,t40210_ok]
  decide +kernel
def t19328 : CertTree := (.branch false t40201 [(2,t40202),(5,t40203),(6,t40204),(8,t40205)])
theorem t19328_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,0,6,0,5] [] [] t19328 = true := by
  dsimp only [t19328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40201_ok,t40202_ok,t40203_ok,t40204_ok,t40205_ok]
  decide +kernel
def t19327 : CertTree := (.branch false t40196 [(3,t40197),(5,t40198),(6,t40199),(8,t40200)])
theorem t19327_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,0,6,0,5] [] [] t19327 = true := by
  dsimp only [t19327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40196_ok,t40197_ok,t40198_ok,t40199_ok,t40200_ok]
  decide +kernel
def t19326 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t19326_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,6,0,5] [7] [] t19326 = true := by
  decide +kernel
def t19325 : CertTree := (.branch false t40191 [(2,t40192),(3,t40193),(5,t40194),(7,t40195)])
theorem t19325_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,0,7,5] [] [] t19325 = true := by
  dsimp only [t19325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40191_ok,t40192_ok,t40193_ok,t40194_ok,t40195_ok]
  decide +kernel
def t19324 : CertTree := (.branch false t40186 [(2,t40187),(3,t40188),(5,t40189),(8,t40190)])
theorem t19324_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,7,0,5] [] [] t19324 = true := by
  dsimp only [t19324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40186_ok,t40187_ok,t40188_ok,t40189_ok,t40190_ok]
  decide +kernel
def t19323 : CertTree := (.branch false t40181 [(2,t40182),(3,t40183),(7,t40184),(8,t40185)])
theorem t19323_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,6,0,0,5] [] [] t19323 = true := by
  dsimp only [t19323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40181_ok,t40182_ok,t40183_ok,t40184_ok,t40185_ok]
  decide +kernel
def t19322 : CertTree := (.branch false t40176 [(2,t40177),(5,t40178),(7,t40179),(8,t40180)])
theorem t19322_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,6,0,0,5] [] [] t19322 = true := by
  dsimp only [t19322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40176_ok,t40177_ok,t40178_ok,t40179_ok,t40180_ok]
  decide +kernel
def t19321 : CertTree := (.branch false t40171 [(3,t40172),(5,t40173),(7,t40174),(8,t40175)])
theorem t19321_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,6,0,0,5] [] [] t19321 = true := by
  dsimp only [t19321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40171_ok,t40172_ok,t40173_ok,t40174_ok,t40175_ok]
  decide +kernel
def t19320 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t19320_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,0,0,5] [7] [] t19320 = true := by
  decide +kernel
def t7001 : CertTree := (.branch false t19326 [(2,t19327),(3,t19328),(5,t19329),(6,t19330),(8,t19331)])
theorem t7001_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,6,0,5] [] [] t7001 = true := by
  dsimp only [t7001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19326_ok,t19327_ok,t19328_ok,t19329_ok,t19330_ok,t19331_ok]
  decide +kernel
def t7000 : CertTree := (.branch false t19320 [(2,t19321),(3,t19322),(5,t19323),(7,t19324),(8,t19325)])
theorem t7000_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,6,0,0,5] [] [] t7000 = true := by
  dsimp only [t7000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19320_ok,t19321_ok,t19322_ok,t19323_ok,t19324_ok,t19325_ok]
  decide +kernel
end Pure11L72
