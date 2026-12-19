import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230472 : CertTree := (.conflictDup 2 5 5 9)
theorem t230472_ok : checkTreeNode 11 72 19 [1,12,4,18,6,9,11,3,5,2] [] [] t230472 = true := by
  decide +kernel
def t230471 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t230471_ok : checkTreeNode 11 72 19 [1,12,4,0,6,9,11,3,5,2] [18] [] t230471 = true := by
  decide +kernel
def t230124 : CertTree := (.branch false t230471 [(3,t230472)])
theorem t230124_ok : checkTreeNode 11 72 18 [1,12,4,0,6,9,11,3,5,2] [] [] t230124 = true := by
  dsimp only [t230124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230471_ok,t230472_ok]
  decide +kernel
def t229309 : CertTree := (.conflictDup 0 4 6 10)
theorem t229309_ok : checkTreeNode 11 72 17 [1,5,16,4,11,8,14,3,7,2] [13] [] t229309 = true := by
  decide +kernel
def t229308 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229308_ok : checkTreeNode 11 72 17 [1,5,0,4,11,8,14,3,7,2] [16,13] [] t229308 = true := by
  decide +kernel
def t229307 : CertTree := (.advance 0 3 t230124)
theorem t229307_ok : checkTreeNode 11 72 17 [1,12,4,0,6,9,11,3,5,2] [] [] t229307 = true := by
  dsimp only [t229307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230124_ok]
  decide +kernel
def t227295 : CertTree := (.branch false t229308 [(2,t229309)])
theorem t227295_ok : checkTreeNode 11 72 16 [1,5,0,4,11,8,14,3,7,2] [13] [] t227295 = true := by
  dsimp only [t227295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229308_ok,t229309_ok]
  decide +kernel
def t227294 : CertTree := (.conflictDup 1 3 6 9)
theorem t227294_ok : checkTreeNode 11 72 16 [1,5,15,4,14,7,9,3,8,2] [] [] t227294 = true := by
  decide +kernel
def t227293 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t227293_ok : checkTreeNode 11 72 16 [1,5,0,4,14,7,9,3,8,2] [15] [] t227293 = true := by
  decide +kernel
def t227292 : CertTree := (.advance 1 3 t229307)
theorem t227292_ok : checkTreeNode 11 72 16 [1,12,4,0,6,9,11,3,5,2] [] [] t227292 = true := by
  dsimp only [t227292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229307_ok]
  decide +kernel
def t227291 : CertTree := (.conflictDup 5 8 8 10)
theorem t227291_ok : checkTreeNode 11 72 16 [1,6,4,0,8,5,9,3,15,2] [] [] t227291 = true := by
  decide +kernel
def t227290 : CertTree := (.conflictDup 1 4 4 8)
theorem t227290_ok : checkTreeNode 11 72 16 [1,6,4,15,8,5,9,3,0,2] [] [] t227290 = true := by
  decide +kernel
def t227289 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t227289_ok : checkTreeNode 11 72 16 [1,6,4,0,8,5,9,3,0,2] [15] [] t227289 = true := by
  decide +kernel
def t223515 : CertTree := (.advance 3 5 t227295)
theorem t223515_ok : checkTreeNode 11 72 15 [1,5,0,4,11,8,14,3,7,2] [13] [] t223515 = true := by
  dsimp only [t223515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227295_ok]
  decide +kernel
def t223514 : CertTree := (.conflictDup 1 3 4 6)
theorem t223514_ok : checkTreeNode 11 72 15 [1,5,14,4,11,8,0,3,7,2] [13] [] t223514 = true := by
  decide +kernel
def t223513 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223513_ok : checkTreeNode 11 72 15 [1,5,0,4,11,8,0,3,7,2] [14,13] [] t223513 = true := by
  decide +kernel
def t223512 : CertTree := (.branch false t227293 [(2,t227294)])
theorem t223512_ok : checkTreeNode 11 72 15 [1,5,0,4,14,7,9,3,8,2] [] [] t223512 = true := by
  dsimp only [t223512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227293_ok,t227294_ok]
  decide +kernel
def t223511 : CertTree := (.conflictDup 0 3 6 9)
theorem t223511_ok : checkTreeNode 11 72 15 [1,5,14,4,0,7,9,3,8,2] [] [] t223511 = true := by
  decide +kernel
def t223510 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t223510_ok : checkTreeNode 11 72 15 [1,5,0,4,0,7,9,3,8,2] [14] [] t223510 = true := by
  decide +kernel
def t223509 : CertTree := (.advance 4 6 t227292)
theorem t223509_ok : checkTreeNode 11 72 15 [1,12,4,0,6,9,11,3,5,2] [] [] t223509 = true := by
  dsimp only [t223509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227292_ok]
  decide +kernel
def t223508 : CertTree := (.branch false t227289 [(3,t227290),(8,t227291)])
theorem t223508_ok : checkTreeNode 11 72 15 [1,6,4,0,8,5,9,3,0,2] [] [] t223508 = true := by
  dsimp only [t223508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227289_ok,t227290_ok,t227291_ok]
  decide +kernel
def t214642 : CertTree := (.conflictDup 4 6 6 9)
theorem t214642_ok : checkTreeNode 11 72 14 [1,5,0,4,13,8,11,3,7,2] [] [] t214642 = true := by
  decide +kernel
def t214641 : CertTree := (.conflictDup 0 4 6 10)
theorem t214641_ok : checkTreeNode 11 72 14 [1,5,13,4,0,8,11,3,7,2] [] [] t214641 = true := by
  decide +kernel
def t214640 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t214640_ok : checkTreeNode 11 72 14 [1,5,0,4,0,8,11,3,7,2] [13] [] t214640 = true := by
  decide +kernel
def t214639 : CertTree := (.conflictDup 3 6 6 9)
theorem t214639_ok : checkTreeNode 11 72 14 [1,5,0,4,11,8,13,3,7,2] [] [] t214639 = true := by
  decide +kernel
def t214638 : CertTree := (.conflictDup 0 3 4 6)
theorem t214638_ok : checkTreeNode 11 72 14 [1,5,13,4,11,8,0,3,7,2] [] [] t214638 = true := by
  decide +kernel
def t214637 : CertTree := (.branch false t223513 [(2,t223514),(6,t223515)])
theorem t214637_ok : checkTreeNode 11 72 14 [1,5,0,4,11,8,0,3,7,2] [13] [] t214637 = true := by
  dsimp only [t214637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223513_ok,t223514_ok,t223515_ok]
  decide +kernel
def t214636 : CertTree := (.conflictDup 1 3 6 8)
theorem t214636_ok : checkTreeNode 11 72 14 [1,5,11,4,0,8,13,3,7,2] [] [] t214636 = true := by
  decide +kernel
def t214635 : CertTree := (.conflictDup 0 4 4 6)
theorem t214635_ok : checkTreeNode 11 72 14 [1,5,11,4,13,8,0,3,7,2] [] [] t214635 = true := by
  decide +kernel
def t214634 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t214634_ok : checkTreeNode 11 72 14 [1,5,11,4,0,8,0,3,7,2] [13] [] t214634 = true := by
  decide +kernel
def t214633 : CertTree := (.conflictDup 4 6 6 10)
theorem t214633_ok : checkTreeNode 11 72 14 [1,5,0,4,13,8,7,3,9,2] [] [] t214633 = true := by
  decide +kernel
def t214632 : CertTree := (.conflictDup 0 3 6 9)
theorem t214632_ok : checkTreeNode 11 72 14 [1,5,13,4,0,8,7,3,9,2] [] [] t214632 = true := by
  decide +kernel
def t214631 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214631_ok : checkTreeNode 11 72 14 [1,5,0,4,0,8,7,3,9,2] [13] [] t214631 = true := by
  decide +kernel
def t214630 : CertTree := (.branch false t223510 [(2,t223511),(4,t223512)])
theorem t214630_ok : checkTreeNode 11 72 14 [1,5,0,4,0,7,9,3,8,2] [] [] t214630 = true := by
  dsimp only [t214630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223510_ok,t223511_ok,t223512_ok]
  decide +kernel
def t214629 : CertTree := (.conflictDup 0 2 6 8)
theorem t214629_ok : checkTreeNode 11 72 14 [1,13,4,12,6,9,11,3,5,2] [] [] t214629 = true := by
  decide +kernel
def t214628 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t214628_ok : checkTreeNode 11 72 14 [1,0,4,12,6,9,11,3,5,2] [13] [] t214628 = true := by
  decide +kernel
def t214627 : CertTree := (.advance 6 8 t223509)
theorem t214627_ok : checkTreeNode 11 72 14 [1,12,4,0,6,9,11,3,5,2] [] [] t214627 = true := by
  dsimp only [t214627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223509_ok]
  decide +kernel
def t214626 : CertTree := (.conflictDup 4 6 6 9)
theorem t214626_ok : checkTreeNode 11 72 14 [1,6,4,0,12,9,5,3,13,2] [] [] t214626 = true := by
  decide +kernel
def t214625 : CertTree := (.conflictDup 2 4 5 8)
theorem t214625_ok : checkTreeNode 11 72 14 [1,6,4,13,12,9,5,3,0,2] [] [] t214625 = true := by
  decide +kernel
def t214624 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214624_ok : checkTreeNode 11 72 14 [1,6,4,0,12,9,5,3,0,2] [13] [] t214624 = true := by
  decide +kernel
def t214623 : CertTree := (.conflictDup 2 4 7 9)
theorem t214623_ok : checkTreeNode 11 72 14 [1,6,4,12,0,9,5,3,13,2] [] [] t214623 = true := by
  decide +kernel
def t214622 : CertTree := (.conflictDup 1 4 4 6)
theorem t214622_ok : checkTreeNode 11 72 14 [1,6,4,12,13,9,5,3,0,2] [] [] t214622 = true := by
  decide +kernel
def t214621 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214621_ok : checkTreeNode 11 72 14 [1,6,4,12,0,9,5,3,0,2] [13] [] t214621 = true := by
  decide +kernel
def t214620 : CertTree := (.conflictDup 4 6 6 10)
theorem t214620_ok : checkTreeNode 11 72 14 [1,6,4,0,9,13,5,3,12,2] [] [] t214620 = true := by
  decide +kernel
def t214619 : CertTree := (.conflictDup 2 4 7 10)
theorem t214619_ok : checkTreeNode 11 72 14 [1,6,4,13,9,0,5,3,12,2] [] [] t214619 = true := by
  decide +kernel
def t214618 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t214618_ok : checkTreeNode 11 72 14 [1,6,4,0,9,0,5,3,12,2] [13] [] t214618 = true := by
  decide +kernel
def t214617 : CertTree := (.conflictDup 4 6 6 9)
theorem t214617_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,5,3,13,2] [] [] t214617 = true := by
  decide +kernel
def t214616 : CertTree := (.conflictDup 2 4 5 7)
theorem t214616_ok : checkTreeNode 11 72 14 [1,6,4,13,9,12,5,3,0,2] [] [] t214616 = true := by
  decide +kernel
def t214615 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214615_ok : checkTreeNode 11 72 14 [1,6,4,0,9,12,5,3,0,2] [13] [] t214615 = true := by
  decide +kernel
def t214614 : CertTree := (.conflictDup 2 4 7 9)
theorem t214614_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,5,3,13,2] [] [] t214614 = true := by
  decide +kernel
def t214613 : CertTree := (.conflictDup 3 5 5 8)
theorem t214613_ok : checkTreeNode 11 72 14 [1,6,4,12,9,13,5,3,0,2] [] [] t214613 = true := by
  decide +kernel
def t214612 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214612_ok : checkTreeNode 11 72 14 [1,6,4,12,9,0,5,3,0,2] [13] [] t214612 = true := by
  decide +kernel
def t214611 : CertTree := (.conflictDup 3 6 6 9)
theorem t214611_ok : checkTreeNode 11 72 14 [1,0,4,10,7,5,13,3,6,2] [] [] t214611 = true := by
  decide +kernel
def t214610 : CertTree := (.conflictDup 1 3 3 5)
theorem t214610_ok : checkTreeNode 11 72 14 [1,13,4,10,7,5,0,3,6,2] [] [] t214610 = true := by
  decide +kernel
def t214609 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t214609_ok : checkTreeNode 11 72 14 [1,0,4,10,7,5,0,3,6,2] [13] [] t214609 = true := by
  decide +kernel
def t214608 : CertTree := (.advance 5 7 t223508)
theorem t214608_ok : checkTreeNode 11 72 14 [1,6,4,0,8,5,9,3,0,2] [] [] t214608 = true := by
  dsimp only [t214608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223508_ok]
  decide +kernel
def t196425 : CertTree := (.branch false t214640 [(2,t214641),(4,t214642)])
theorem t196425_ok : checkTreeNode 11 72 13 [1,5,0,4,0,8,11,3,7,2] [] [] t196425 = true := by
  dsimp only [t196425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214640_ok,t214641_ok,t214642_ok]
  decide +kernel
def t196424 : CertTree := (.branch false t214637 [(2,t214638),(6,t214639)])
theorem t196424_ok : checkTreeNode 11 72 13 [1,5,0,4,11,8,0,3,7,2] [] [] t196424 = true := by
  dsimp only [t196424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214637_ok,t214638_ok,t214639_ok]
  decide +kernel
def t196423 : CertTree := (.branch false t214634 [(4,t214635),(6,t214636)])
theorem t196423_ok : checkTreeNode 11 72 13 [1,5,11,4,0,8,0,3,7,2] [] [] t196423 = true := by
  dsimp only [t196423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214634_ok,t214635_ok,t214636_ok]
  decide +kernel
def t196422 : CertTree := (.branch false t214631 [(2,t214632),(4,t214633)])
theorem t196422_ok : checkTreeNode 11 72 13 [1,5,0,4,0,8,7,3,9,2] [] [] t196422 = true := by
  dsimp only [t196422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214631_ok,t214632_ok,t214633_ok]
  decide +kernel
def t196421 : CertTree := (.advance 7 10 t214630)
theorem t196421_ok : checkTreeNode 11 72 13 [1,5,0,4,0,7,9,3,8,2] [] [] t196421 = true := by
  dsimp only [t196421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214630_ok]
  decide +kernel
def t196420 : CertTree := (.conflictDup 3 5 6 10)
theorem t196420_ok : checkTreeNode 11 72 13 [1,0,4,12,9,6,11,3,5,2] [] [] t196420 = true := by
  decide +kernel
def t196419 : CertTree := (.conflictDup 0 3 5 7)
theorem t196419_ok : checkTreeNode 11 72 13 [1,12,4,0,9,6,11,3,5,2] [] [] t196419 = true := by
  decide +kernel
def t196418 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t196418_ok : checkTreeNode 11 72 13 [1,0,4,0,9,6,11,3,5,2] [12] [] t196418 = true := by
  decide +kernel
def t196417 : CertTree := (.conflictDup 3 5 6 10)
theorem t196417_ok : checkTreeNode 11 72 13 [1,0,4,9,12,6,11,3,5,2] [] [] t196417 = true := by
  decide +kernel
def t196416 : CertTree := (.conflictDup 1 4 5 9)
theorem t196416_ok : checkTreeNode 11 72 13 [1,12,4,9,0,6,11,3,5,2] [] [] t196416 = true := by
  decide +kernel
def t196415 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196415_ok : checkTreeNode 11 72 13 [1,0,4,9,0,6,11,3,5,2] [12] [] t196415 = true := by
  decide +kernel
def t196414 : CertTree := (.conflictDup 3 5 6 9)
theorem t196414_ok : checkTreeNode 11 72 13 [1,0,4,9,11,6,12,3,5,2] [] [] t196414 = true := by
  decide +kernel
def t196413 : CertTree := (.conflictDup 0 3 4 6)
theorem t196413_ok : checkTreeNode 11 72 13 [1,12,4,9,11,6,0,3,5,2] [] [] t196413 = true := by
  decide +kernel
def t196412 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t196412_ok : checkTreeNode 11 72 13 [1,0,4,9,11,6,0,3,5,2] [12] [] t196412 = true := by
  decide +kernel
def t196411 : CertTree := (.branch false t214628 [(1,t214629)])
theorem t196411_ok : checkTreeNode 11 72 13 [1,0,4,12,6,9,11,3,5,2] [] [] t196411 = true := by
  dsimp only [t196411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214628_ok,t214629_ok]
  decide +kernel
def t196410 : CertTree := (.advance 0 2 t214627)
theorem t196410_ok : checkTreeNode 11 72 13 [1,12,4,0,6,9,11,3,5,2] [] [] t196410 = true := by
  dsimp only [t196410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214627_ok]
  decide +kernel
def t196409 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t196409_ok : checkTreeNode 11 72 13 [1,0,4,0,6,9,11,3,5,2] [12] [] t196409 = true := by
  decide +kernel
def t196408 : CertTree := (.conflictDup 3 5 6 8)
theorem t196408_ok : checkTreeNode 11 72 13 [1,0,4,9,6,11,12,3,5,2] [] [] t196408 = true := by
  decide +kernel
def t196407 : CertTree := (.conflictDup 0 3 4 6)
theorem t196407_ok : checkTreeNode 11 72 13 [1,12,4,9,6,11,0,3,5,2] [] [] t196407 = true := by
  decide +kernel
def t196406 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t196406_ok : checkTreeNode 11 72 13 [1,0,4,9,6,11,0,3,5,2] [12] [] t196406 = true := by
  decide +kernel
def t196405 : CertTree := (.conflictDup 5 7 8 10)
theorem t196405_ok : checkTreeNode 11 72 13 [1,6,4,0,0,9,5,3,12,2] [] [] t196405 = true := by
  decide +kernel
def t196404 : CertTree := (.branch false t214624 [(3,t214625),(8,t214626)])
theorem t196404_ok : checkTreeNode 11 72 13 [1,6,4,0,12,9,5,3,0,2] [] [] t196404 = true := by
  dsimp only [t196404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214624_ok,t214625_ok,t214626_ok]
  decide +kernel
def t196403 : CertTree := (.branch false t214621 [(4,t214622),(8,t214623)])
theorem t196403_ok : checkTreeNode 11 72 13 [1,6,4,12,0,9,5,3,0,2] [] [] t196403 = true := by
  dsimp only [t196403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214621_ok,t214622_ok,t214623_ok]
  decide +kernel
def t196402 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t196402_ok : checkTreeNode 11 72 13 [1,6,4,0,0,9,5,3,0,2] [12] [] t196402 = true := by
  decide +kernel
def t196401 : CertTree := (.branch false t214618 [(3,t214619),(5,t214620)])
theorem t196401_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,5,3,12,2] [] [] t196401 = true := by
  dsimp only [t196401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214618_ok,t214619_ok,t214620_ok]
  decide +kernel
def t196400 : CertTree := (.branch false t214615 [(3,t214616),(8,t214617)])
theorem t196400_ok : checkTreeNode 11 72 13 [1,6,4,0,9,12,5,3,0,2] [] [] t196400 = true := by
  dsimp only [t196400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214615_ok,t214616_ok,t214617_ok]
  decide +kernel
def t196399 : CertTree := (.branch false t214612 [(5,t214613),(8,t214614)])
theorem t196399_ok : checkTreeNode 11 72 13 [1,6,4,12,9,0,5,3,0,2] [] [] t196399 = true := by
  dsimp only [t196399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214612_ok,t214613_ok,t214614_ok]
  decide +kernel
def t196398 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t196398_ok : checkTreeNode 11 72 13 [1,6,4,0,9,0,5,3,0,2] [12] [] t196398 = true := by
  decide +kernel
def t196397 : CertTree := (.branch false t214609 [(1,t214610),(6,t214611)])
theorem t196397_ok : checkTreeNode 11 72 13 [1,0,4,10,7,5,0,3,6,2] [] [] t196397 = true := by
  dsimp only [t196397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214609_ok,t214610_ok,t214611_ok]
  decide +kernel
def t196396 : CertTree := (.advance 4 6 t214608)
theorem t196396_ok : checkTreeNode 11 72 13 [1,6,4,0,8,5,9,3,0,2] [] [] t196396 = true := by
  dsimp only [t196396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214608_ok]
  decide +kernel
def t167970 : CertTree := (.advance 7 10 t196425)
theorem t167970_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,11,3,7,2] [] [] t167970 = true := by
  dsimp only [t167970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196425_ok]
  decide +kernel
def t167969 : CertTree := (.advance 7 10 t196424)
theorem t167969_ok : checkTreeNode 11 72 12 [1,5,0,4,11,8,0,3,7,2] [] [] t167969 = true := by
  dsimp only [t167969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196424_ok]
  decide +kernel
def t167968 : CertTree := (.advance 7 10 t196423)
theorem t167968_ok : checkTreeNode 11 72 12 [1,5,11,4,0,8,0,3,7,2] [] [] t167968 = true := by
  dsimp only [t167968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196423_ok]
  decide +kernel
def t167967 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t167967_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,0,3,7,2] [11] [] t167967 = true := by
  decide +kernel
def t167966 : CertTree := (.advance 7 9 t196422)
theorem t167966_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,7,3,9,2] [] [] t167966 = true := by
  dsimp only [t167966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196422_ok]
  decide +kernel
def t167965 : CertTree := (.conflictDup 3 5 8 10)
theorem t167965_ok : checkTreeNode 11 72 12 [1,5,0,4,9,8,7,3,11,2] [] [] t167965 = true := by
  decide +kernel
def t167964 : CertTree := (.conflictDup 2 4 5 7)
theorem t167964_ok : checkTreeNode 11 72 12 [1,5,11,4,9,8,7,3,0,2] [] [] t167964 = true := by
  decide +kernel
def t167963 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167963_ok : checkTreeNode 11 72 12 [1,5,0,4,9,8,7,3,0,2] [11] [] t167963 = true := by
  decide +kernel
def t167962 : CertTree := (.conflictDup 5 7 7 10)
theorem t167962_ok : checkTreeNode 11 72 12 [1,5,0,4,8,9,7,3,11,2] [] [] t167962 = true := by
  decide +kernel
def t167961 : CertTree := (.conflictDup 1 3 5 7)
theorem t167961_ok : checkTreeNode 11 72 12 [1,5,11,4,8,9,7,3,0,2] [] [] t167961 = true := by
  decide +kernel
def t167960 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167960_ok : checkTreeNode 11 72 12 [1,5,0,4,8,9,7,3,0,2] [11] [] t167960 = true := by
  decide +kernel
def t167959 : CertTree := (.conflictDup 2 4 8 10)
theorem t167959_ok : checkTreeNode 11 72 12 [1,5,9,4,8,0,7,3,11,2] [] [] t167959 = true := by
  decide +kernel
def t167958 : CertTree := (.conflictDup 2 5 5 8)
theorem t167958_ok : checkTreeNode 11 72 12 [1,5,9,4,8,11,7,3,0,2] [] [] t167958 = true := by
  decide +kernel
def t167957 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167957_ok : checkTreeNode 11 72 12 [1,5,9,4,8,0,7,3,0,2] [11] [] t167957 = true := by
  decide +kernel
def t167956 : CertTree := (.conflictDup 1 3 8 10)
theorem t167956_ok : checkTreeNode 11 72 12 [1,5,8,4,0,9,7,3,11,2] [] [] t167956 = true := by
  decide +kernel
def t167955 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t167955_ok : checkTreeNode 11 72 12 [1,5,8,4,11,9,7,3,0,2] [] [] t167955 = true := by
  decide +kernel
def t167954 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t167954_ok : checkTreeNode 11 72 12 [1,5,8,4,0,9,7,3,0,2] [11] [] t167954 = true := by
  decide +kernel
def t167953 : CertTree := (.advance 6 8 t196421)
theorem t167953_ok : checkTreeNode 11 72 12 [1,5,0,4,0,7,9,3,8,2] [] [] t167953 = true := by
  dsimp only [t167953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196421_ok]
  decide +kernel
def t167952 : CertTree := (.branch false t196418 [(1,t196419),(3,t196420)])
theorem t167952_ok : checkTreeNode 11 72 12 [1,0,4,0,9,6,11,3,5,2] [] [] t167952 = true := by
  dsimp only [t167952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196418_ok,t196419_ok,t196420_ok]
  decide +kernel
def t167951 : CertTree := (.conflictDup 2 4 4 6)
theorem t167951_ok : checkTreeNode 11 72 12 [1,0,4,11,9,6,0,3,5,2] [] [] t167951 = true := by
  decide +kernel
def t167950 : CertTree := (.conflictDup 1 3 4 6)
theorem t167950_ok : checkTreeNode 11 72 12 [1,11,4,0,9,6,0,3,5,2] [] [] t167950 = true := by
  decide +kernel
def t167949 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t167949_ok : checkTreeNode 11 72 12 [1,0,4,0,9,6,0,3,5,2] [11] [] t167949 = true := by
  decide +kernel
def t167948 : CertTree := (.branch false t196415 [(1,t196416),(4,t196417)])
theorem t167948_ok : checkTreeNode 11 72 12 [1,0,4,9,0,6,11,3,5,2] [] [] t167948 = true := by
  dsimp only [t167948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196415_ok,t196416_ok,t196417_ok]
  decide +kernel
def t167947 : CertTree := (.branch false t196412 [(1,t196413),(6,t196414)])
theorem t167947_ok : checkTreeNode 11 72 12 [1,0,4,9,11,6,0,3,5,2] [] [] t167947 = true := by
  dsimp only [t167947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196412_ok,t196413_ok,t196414_ok]
  decide +kernel
def t167946 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t167946_ok : checkTreeNode 11 72 12 [1,11,4,9,0,6,0,3,5,2] [] [] t167946 = true := by
  decide +kernel
def t167945 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t167945_ok : checkTreeNode 11 72 12 [1,0,4,9,0,6,0,3,5,2] [11] [] t167945 = true := by
  decide +kernel
def t167944 : CertTree := (.branch false t196409 [(1,t196410),(3,t196411)])
theorem t167944_ok : checkTreeNode 11 72 12 [1,0,4,0,6,9,11,3,5,2] [] [] t167944 = true := by
  dsimp only [t167944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196409_ok,t196410_ok,t196411_ok]
  decide +kernel
def t167943 : CertTree := (.conflictDup 2 4 4 6)
theorem t167943_ok : checkTreeNode 11 72 12 [1,0,4,11,6,9,0,3,5,2] [] [] t167943 = true := by
  decide +kernel
def t167942 : CertTree := (.conflictDup 1 3 4 6)
theorem t167942_ok : checkTreeNode 11 72 12 [1,11,4,0,6,9,0,3,5,2] [] [] t167942 = true := by
  decide +kernel
def t167941 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t167941_ok : checkTreeNode 11 72 12 [1,0,4,0,6,9,0,3,5,2] [11] [] t167941 = true := by
  decide +kernel
def t167940 : CertTree := (.conflictDup 2 5 6 9)
theorem t167940_ok : checkTreeNode 11 72 12 [1,0,4,9,6,0,11,3,5,2] [] [] t167940 = true := by
  decide +kernel
def t167939 : CertTree := (.branch false t196406 [(1,t196407),(6,t196408)])
theorem t167939_ok : checkTreeNode 11 72 12 [1,0,4,9,6,11,0,3,5,2] [] [] t167939 = true := by
  dsimp only [t167939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196406_ok,t196407_ok,t196408_ok]
  decide +kernel
def t167938 : CertTree := (.conflictDup 1 3 3 5)
theorem t167938_ok : checkTreeNode 11 72 12 [1,11,4,9,6,0,0,3,5,2] [] [] t167938 = true := by
  decide +kernel
def t167937 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t167937_ok : checkTreeNode 11 72 12 [1,0,4,9,6,0,0,3,5,2] [11] [] t167937 = true := by
  decide +kernel
def t167936 : CertTree := (.branch false t196402 [(3,t196403),(4,t196404),(8,t196405)])
theorem t167936_ok : checkTreeNode 11 72 12 [1,6,4,0,0,9,5,3,0,2] [] [] t167936 = true := by
  dsimp only [t167936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196402_ok,t196403_ok,t196404_ok,t196405_ok]
  decide +kernel
def t167935 : CertTree := (.branch false t196398 [(3,t196399),(5,t196400),(8,t196401)])
theorem t167935_ok : checkTreeNode 11 72 12 [1,6,4,0,9,0,5,3,0,2] [] [] t167935 = true := by
  dsimp only [t167935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196398_ok,t196399_ok,t196400_ok,t196401_ok]
  decide +kernel
def t167934 : CertTree := (.advance 4 6 t196397)
theorem t167934_ok : checkTreeNode 11 72 12 [1,0,4,10,7,5,0,3,6,2] [] [] t167934 = true := by
  dsimp only [t167934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196397_ok]
  decide +kernel
def t167933 : CertTree := (.advance 6 8 t196396)
theorem t167933_ok : checkTreeNode 11 72 12 [1,6,4,0,8,5,9,3,0,2] [] [] t167933 = true := by
  dsimp only [t167933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196396_ok]
  decide +kernel
def t131395 : CertTree := (.branch false t167967 [(2,t167968),(4,t167969),(6,t167970)])
theorem t131395_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,0,3,7,2] [] [] t131395 = true := by
  dsimp only [t131395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167967_ok,t167968_ok,t167969_ok,t167970_ok]
  decide +kernel
def t131394 : CertTree := (.advance 8 10 t167966)
theorem t131394_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,7,3,9,2] [] [] t131394 = true := by
  dsimp only [t131394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167966_ok]
  decide +kernel
def t131393 : CertTree := (.branch false t167963 [(2,t167964),(8,t167965)])
theorem t131393_ok : checkTreeNode 11 72 11 [1,5,0,4,9,8,7,3,0,2] [] [] t131393 = true := by
  dsimp only [t131393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167963_ok,t167964_ok,t167965_ok]
  decide +kernel
def t131392 : CertTree := (.branch false t167960 [(2,t167961),(8,t167962)])
theorem t131392_ok : checkTreeNode 11 72 11 [1,5,0,4,8,9,7,3,0,2] [] [] t131392 = true := by
  dsimp only [t131392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167960_ok,t167961_ok,t167962_ok]
  decide +kernel
def t131391 : CertTree := (.branch false t167957 [(5,t167958),(8,t167959)])
theorem t131391_ok : checkTreeNode 11 72 11 [1,5,9,4,8,0,7,3,0,2] [] [] t131391 = true := by
  dsimp only [t131391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167957_ok,t167958_ok,t167959_ok]
  decide +kernel
def t131390 : CertTree := (.branch false t167954 [(4,t167955),(8,t167956)])
theorem t131390_ok : checkTreeNode 11 72 11 [1,5,8,4,0,9,7,3,0,2] [] [] t131390 = true := by
  dsimp only [t131390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167954_ok,t167955_ok,t167956_ok]
  decide +kernel
def t131389 : CertTree := (.advance 7 9 t167953)
theorem t131389_ok : checkTreeNode 11 72 11 [1,5,0,4,0,7,9,3,8,2] [] [] t131389 = true := by
  dsimp only [t131389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167953_ok]
  decide +kernel
def t131388 : CertTree := (.conflictDup 5 7 7 10)
theorem t131388_ok : checkTreeNode 11 72 11 [1,5,0,4,9,7,8,3,10,2] [] [] t131388 = true := by
  decide +kernel
def t131387 : CertTree := (.conflictDup 1 3 5 7)
theorem t131387_ok : checkTreeNode 11 72 11 [1,5,10,4,9,7,8,3,0,2] [] [] t131387 = true := by
  decide +kernel
def t131386 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131386_ok : checkTreeNode 11 72 11 [1,5,0,4,9,7,8,3,0,2] [10] [] t131386 = true := by
  decide +kernel
def t131385 : CertTree := (.conflictDup 3 5 8 10)
theorem t131385_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,0,3,10,2] [9] [] t131385 = true := by
  decide +kernel
def t131384 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131384_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,10,3,0,2] [9] [] t131384 = true := by
  decide +kernel
def t131383 : CertTree := (.conflictDup 1 3 4 6)
theorem t131383_ok : checkTreeNode 11 72 11 [1,5,10,4,8,7,0,3,0,2] [9] [] t131383 = true := by
  decide +kernel
def t131382 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131382_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,0,3,0,2] [10,9] [] t131382 = true := by
  decide +kernel
def t131381 : CertTree := (.conflictDup 6 8 8 10)
theorem t131381_ok : checkTreeNode 11 72 11 [1,5,0,4,7,8,9,3,10,2] [] [] t131381 = true := by
  decide +kernel
def t131380 : CertTree := (.conflictDup 0 4 5 8)
theorem t131380_ok : checkTreeNode 11 72 11 [1,5,10,4,7,8,9,3,0,2] [] [] t131380 = true := by
  decide +kernel
def t131379 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131379_ok : checkTreeNode 11 72 11 [1,5,0,4,7,8,9,3,0,2] [10] [] t131379 = true := by
  decide +kernel
def t131378 : CertTree := (.conflictDup 4 6 7 10)
theorem t131378_ok : checkTreeNode 11 72 11 [1,5,0,4,7,8,0,3,10,2] [9] [] t131378 = true := by
  decide +kernel
def t131377 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131377_ok : checkTreeNode 11 72 11 [1,5,0,4,7,8,10,3,0,2] [9] [] t131377 = true := by
  decide +kernel
def t131376 : CertTree := (.conflictDup 1 3 4 6)
theorem t131376_ok : checkTreeNode 11 72 11 [1,5,10,4,7,8,0,3,0,2] [9] [] t131376 = true := by
  decide +kernel
def t131375 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t131375_ok : checkTreeNode 11 72 11 [1,5,0,4,7,8,0,3,0,2] [10,9] [] t131375 = true := by
  decide +kernel
def t131374 : CertTree := (.branch false t167949 [(1,t167950),(3,t167951),(6,t167952)])
theorem t131374_ok : checkTreeNode 11 72 11 [1,0,4,0,9,6,0,3,5,2] [] [] t131374 = true := by
  dsimp only [t131374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167949_ok,t167950_ok,t167951_ok,t167952_ok]
  decide +kernel
def t131373 : CertTree := (.branch false t167945 [(1,t167946),(4,t167947),(6,t167948)])
theorem t131373_ok : checkTreeNode 11 72 11 [1,0,4,9,0,6,0,3,5,2] [] [] t131373 = true := by
  dsimp only [t131373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167945_ok,t167946_ok,t167947_ok,t167948_ok]
  decide +kernel
def t131372 : CertTree := (.branch false t167941 [(1,t167942),(3,t167943),(6,t167944)])
theorem t131372_ok : checkTreeNode 11 72 11 [1,0,4,0,6,9,0,3,5,2] [] [] t131372 = true := by
  dsimp only [t131372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167941_ok,t167942_ok,t167943_ok,t167944_ok]
  decide +kernel
def t131371 : CertTree := (.branch false t167937 [(1,t167938),(5,t167939),(6,t167940)])
theorem t131371_ok : checkTreeNode 11 72 11 [1,0,4,9,6,0,0,3,5,2] [] [] t131371 = true := by
  dsimp only [t131371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167937_ok,t167938_ok,t167939_ok,t167940_ok]
  decide +kernel
def t131370 : CertTree := (.advance 0 3 t167936)
theorem t131370_ok : checkTreeNode 11 72 11 [1,6,4,0,0,9,5,3,0,2] [] [] t131370 = true := by
  dsimp only [t131370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167936_ok]
  decide +kernel
def t131369 : CertTree := (.advance 0 3 t167935)
theorem t131369_ok : checkTreeNode 11 72 11 [1,6,4,0,9,0,5,3,0,2] [] [] t131369 = true := by
  dsimp only [t131369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167935_ok]
  decide +kernel
def t131368 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(1429,p 0xb10830e1882)] [])
theorem t131368_ok : checkTreeNode 11 72 11 [1,0,4,0,7,5,10,3,6,2] [] [] t131368 = true := by
  decide +kernel
def t131367 : CertTree := (.advance 7 10 t167934)
theorem t131367_ok : checkTreeNode 11 72 11 [1,0,4,10,7,5,0,3,6,2] [] [] t131367 = true := by
  dsimp only [t131367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167934_ok]
  decide +kernel
def t131366 : CertTree := (.conflictDup 0 2 7 10)
theorem t131366_ok : checkTreeNode 11 72 11 [1,10,4,0,7,5,0,3,6,2] [] [] t131366 = true := by
  decide +kernel
def t131365 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x10738b10830e1882)] [])
theorem t131365_ok : checkTreeNode 11 72 11 [1,0,4,0,7,5,0,3,6,2] [10] [] t131365 = true := by
  decide +kernel
def t131364 : CertTree := (.advance 0 3 t167933)
theorem t131364_ok : checkTreeNode 11 72 11 [1,6,4,0,8,5,9,3,0,2] [] [] t131364 = true := by
  dsimp only [t131364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167933_ok]
  decide +kernel
def t91744 : CertTree := (.advance 7 9 t131395)
theorem t91744_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,0,3,7,2] [] [] t91744 = true := by
  dsimp only [t91744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131395_ok]
  decide +kernel
def t91743 : CertTree := (.advance 6 8 t131394)
theorem t91743_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,7,3,9,2] [] [] t91743 = true := by
  dsimp only [t91743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131394_ok]
  decide +kernel
def t91742 : CertTree := (.advance 6 8 t131393)
theorem t91742_ok : checkTreeNode 11 72 10 [1,5,0,4,9,8,7,3,0,2] [] [] t91742 = true := by
  dsimp only [t91742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131393_ok]
  decide +kernel
def t91741 : CertTree := (.conflictDup 1 4 5 8)
theorem t91741_ok : checkTreeNode 11 72 10 [1,5,9,4,0,8,7,3,0,2] [] [] t91741 = true := by
  decide +kernel
def t91740 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91740_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,7,3,0,2] [9] [] t91740 = true := by
  decide +kernel
def t91739 : CertTree := (.conflictDup 3 5 7 9)
theorem t91739_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,7,3,9,2] [] [] t91739 = true := by
  decide +kernel
def t91738 : CertTree := (.advance 6 8 t131392)
theorem t91738_ok : checkTreeNode 11 72 10 [1,5,0,4,8,9,7,3,0,2] [] [] t91738 = true := by
  dsimp only [t91738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131392_ok]
  decide +kernel
def t91737 : CertTree := (.advance 6 8 t131391)
theorem t91737_ok : checkTreeNode 11 72 10 [1,5,9,4,8,0,7,3,0,2] [] [] t91737 = true := by
  dsimp only [t91737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131391_ok]
  decide +kernel
def t91736 : CertTree := (.dual 10003 [(357,p 0x54a4a0524e44831439882c418820c2),(1072,p 0x54a4a0524e44731431882c418820c2),(714,p 0xa4a4318c)] [])
theorem t91736_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,7,3,0,2] [9] [] t91736 = true := by
  decide +kernel
def t91735 : CertTree := (.conflictDup 0 3 7 10)
theorem t91735_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,7,3,9,2] [] [] t91735 = true := by
  decide +kernel
def t91734 : CertTree := (.advance 6 8 t131390)
theorem t91734_ok : checkTreeNode 11 72 10 [1,5,8,4,0,9,7,3,0,2] [] [] t91734 = true := by
  dsimp only [t91734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131390_ok]
  decide +kernel
def t91733 : CertTree := (.conflictDup 1 3 3 5)
theorem t91733_ok : checkTreeNode 11 72 10 [1,5,8,4,9,0,7,3,0,2] [] [] t91733 = true := by
  decide +kernel
def t91732 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t91732_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,7,3,0,2] [9] [] t91732 = true := by
  decide +kernel
def t91731 : CertTree := (.advance 8 10 t131389)
theorem t91731_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,9,3,8,2] [] [] t91731 = true := by
  dsimp only [t91731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131389_ok]
  decide +kernel
def t91730 : CertTree := (.conflictDup 3 5 7 10)
theorem t91730_ok : checkTreeNode 11 72 10 [1,5,0,4,9,7,0,3,8,2] [] [] t91730 = true := by
  decide +kernel
def t91729 : CertTree := (.conflictDup 2 4 7 10)
theorem t91729_ok : checkTreeNode 11 72 10 [1,5,9,4,0,7,0,3,8,2] [] [] t91729 = true := by
  decide +kernel
def t91728 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t91728_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,0,3,8,2] [9] [] t91728 = true := by
  decide +kernel
def t91727 : CertTree := (.conflictDup 6 8 8 10)
theorem t91727_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,8,3,9,2] [] [] t91727 = true := by
  decide +kernel
def t91726 : CertTree := (.branch false t131386 [(2,t131387),(8,t131388)])
theorem t91726_ok : checkTreeNode 11 72 10 [1,5,0,4,9,7,8,3,0,2] [] [] t91726 = true := by
  dsimp only [t91726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131386_ok,t131387_ok,t131388_ok]
  decide +kernel
def t91725 : CertTree := (.conflictDup 1 4 5 8)
theorem t91725_ok : checkTreeNode 11 72 10 [1,5,9,4,0,7,8,3,0,2] [] [] t91725 = true := by
  decide +kernel
def t91724 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91724_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,8,3,0,2] [9] [] t91724 = true := by
  decide +kernel
def t91723 : CertTree := (.conflictDup 3 5 7 9)
theorem t91723_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,0,3,9,2] [] [] t91723 = true := by
  decide +kernel
def t91722 : CertTree := (.conflictDup 3 5 6 8)
theorem t91722_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,9,3,0,2] [] [] t91722 = true := by
  decide +kernel
def t91721 : CertTree := (.conflictDup 0 3 4 6)
theorem t91721_ok : checkTreeNode 11 72 10 [1,5,9,4,8,7,0,3,0,2] [] [] t91721 = true := by
  decide +kernel
def t91720 : CertTree := (.branch false t131382 [(2,t131383),(6,t131384),(8,t131385)])
theorem t91720_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,0,3,0,2] [9] [] t91720 = true := by
  dsimp only [t91720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131382_ok,t131383_ok,t131384_ok,t131385_ok]
  decide +kernel
def t91719 : CertTree := (.conflictDup 0 3 7 10)
theorem t91719_ok : checkTreeNode 11 72 10 [1,5,8,4,0,7,0,3,9,2] [] [] t91719 = true := by
  decide +kernel
def t91718 : CertTree := (.conflictDup 2 4 6 8)
theorem t91718_ok : checkTreeNode 11 72 10 [1,5,8,4,0,7,9,3,0,2] [] [] t91718 = true := by
  decide +kernel
def t91717 : CertTree := (.conflictDup 1 3 3 5)
theorem t91717_ok : checkTreeNode 11 72 10 [1,5,8,4,9,7,0,3,0,2] [] [] t91717 = true := by
  decide +kernel
def t91716 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91716_ok : checkTreeNode 11 72 10 [1,5,8,4,0,7,0,3,0,2] [9] [] t91716 = true := by
  decide +kernel
def t91715 : CertTree := (.conflictDup 3 5 8 10)
theorem t91715_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,0,3,9,2] [] [] t91715 = true := by
  decide +kernel
def t91714 : CertTree := (.branch false t131379 [(2,t131380),(8,t131381)])
theorem t91714_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,9,3,0,2] [] [] t91714 = true := by
  dsimp only [t91714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131379_ok,t131380_ok,t131381_ok]
  decide +kernel
def t91713 : CertTree := (.conflictDup 0 3 4 6)
theorem t91713_ok : checkTreeNode 11 72 10 [1,5,9,4,7,8,0,3,0,2] [] [] t91713 = true := by
  decide +kernel
def t91712 : CertTree := (.branch false t131375 [(2,t131376),(6,t131377),(8,t131378)])
theorem t91712_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,0,3,0,2] [9] [] t91712 = true := by
  dsimp only [t91712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131375_ok,t131376_ok,t131377_ok,t131378_ok]
  decide +kernel
def t91711 : CertTree := (.dual 8 [(1,p 0x44b10830e1882),(1,p 0x3c910830e1882)] [])
theorem t91711_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,9,3,5,2] [] [] t91711 = true := by
  decide +kernel
def t91710 : CertTree := (.advance 7 10 t131374)
theorem t91710_ok : checkTreeNode 11 72 10 [1,0,4,0,9,6,0,3,5,2] [] [] t91710 = true := by
  dsimp only [t91710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131374_ok]
  decide +kernel
def t91709 : CertTree := (.advance 7 10 t131373)
theorem t91709_ok : checkTreeNode 11 72 10 [1,0,4,9,0,6,0,3,5,2] [] [] t91709 = true := by
  dsimp only [t91709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131373_ok]
  decide +kernel
def t91708 : CertTree := (.conflictDup 0 2 7 10)
theorem t91708_ok : checkTreeNode 11 72 10 [1,9,4,0,0,6,0,3,5,2] [] [] t91708 = true := by
  decide +kernel
def t91707 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t91707_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,0,3,5,2] [9] [] t91707 = true := by
  decide +kernel
def t91706 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t91706_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,9,3,5,2] [] [] t91706 = true := by
  decide +kernel
def t91705 : CertTree := (.advance 7 10 t131372)
theorem t91705_ok : checkTreeNode 11 72 10 [1,0,4,0,6,9,0,3,5,2] [] [] t91705 = true := by
  dsimp only [t91705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131372_ok]
  decide +kernel
def t91704 : CertTree := (.advance 7 10 t131371)
theorem t91704_ok : checkTreeNode 11 72 10 [1,0,4,9,6,0,0,3,5,2] [] [] t91704 = true := by
  dsimp only [t91704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131371_ok]
  decide +kernel
def t91703 : CertTree := (.conflictDup 0 2 7 10)
theorem t91703_ok : checkTreeNode 11 72 10 [1,9,4,0,6,0,0,3,5,2] [] [] t91703 = true := by
  decide +kernel
def t91702 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t91702_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,0,3,5,2] [9] [] t91702 = true := by
  decide +kernel
def t91701 : CertTree := (.conflictDup 5 7 8 10)
theorem t91701_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,5,3,9,2] [] [] t91701 = true := by
  decide +kernel
def t91700 : CertTree := (.conflictDup 2 4 4 6)
theorem t91700_ok : checkTreeNode 11 72 10 [1,0,4,9,7,6,5,3,0,2] [] [] t91700 = true := by
  decide +kernel
def t91699 : CertTree := (.conflictDup 0 3 5 8)
theorem t91699_ok : checkTreeNode 11 72 10 [1,9,4,0,7,6,5,3,0,2] [] [] t91699 = true := by
  decide +kernel
def t91698 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t91698_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,5,3,0,2] [9] [] t91698 = true := by
  decide +kernel
def t91697 : CertTree := (.conflictDup 5 7 7 9)
theorem t91697_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,5,3,9,2] [] [] t91697 = true := by
  decide +kernel
def t91696 : CertTree := (.conflictDup 3 5 5 8)
theorem t91696_ok : checkTreeNode 11 72 10 [1,0,4,9,6,7,5,3,0,2] [] [] t91696 = true := by
  decide +kernel
def t91695 : CertTree := (.conflictDup 1 3 4 6)
theorem t91695_ok : checkTreeNode 11 72 10 [1,9,4,0,6,7,5,3,0,2] [] [] t91695 = true := by
  decide +kernel
def t91694 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t91694_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,5,3,0,2] [9] [] t91694 = true := by
  decide +kernel
def t91693 : CertTree := (.conflictDup 2 4 8 10)
theorem t91693_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,5,3,9,2] [] [] t91693 = true := by
  decide +kernel
def t91692 : CertTree := (.conflictDup 2 5 5 8)
theorem t91692_ok : checkTreeNode 11 72 10 [1,0,4,7,6,9,5,3,0,2] [] [] t91692 = true := by
  decide +kernel
def t91691 : CertTree := (.conflictDup 1 3 3 5)
theorem t91691_ok : checkTreeNode 11 72 10 [1,9,4,7,6,0,5,3,0,2] [] [] t91691 = true := by
  decide +kernel
def t91690 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91690_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,5,3,0,2] [9] [] t91690 = true := by
  decide +kernel
def t91689 : CertTree := (.conflictDup 5 7 7 9)
theorem t91689_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,5,3,9,2] [] [] t91689 = true := by
  decide +kernel
def t91688 : CertTree := (.conflictDup 3 5 5 8)
theorem t91688_ok : checkTreeNode 11 72 10 [1,0,4,6,9,7,5,3,0,2] [] [] t91688 = true := by
  decide +kernel
def t91687 : CertTree := (.conflictDup 0 2 2 4)
theorem t91687_ok : checkTreeNode 11 72 10 [1,9,4,6,0,7,5,3,0,2] [] [] t91687 = true := by
  decide +kernel
def t91686 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t91686_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,5,3,0,2] [9] [] t91686 = true := by
  decide +kernel
def t91685 : CertTree := (.conflictDup 2 5 6 9)
theorem t91685_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,5,3,9,2] [] [] t91685 = true := by
  decide +kernel
def t91684 : CertTree := (.conflictDup 2 5 5 8)
theorem t91684_ok : checkTreeNode 11 72 10 [1,0,4,6,7,9,5,3,0,2] [] [] t91684 = true := by
  decide +kernel
def t91683 : CertTree := (.conflictDup 1 3 3 5)
theorem t91683_ok : checkTreeNode 11 72 10 [1,9,4,6,7,0,5,3,0,2] [] [] t91683 = true := by
  decide +kernel
def t91682 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91682_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,5,3,0,2] [9] [] t91682 = true := by
  decide +kernel
def t91681 : CertTree := (.conflictDup 0 3 8 10)
theorem t91681_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,5,3,9,2] [] [] t91681 = true := by
  decide +kernel
def t91680 : CertTree := (.advance 1 3 t131370)
theorem t91680_ok : checkTreeNode 11 72 10 [1,6,4,0,0,9,5,3,0,2] [] [] t91680 = true := by
  dsimp only [t91680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131370_ok]
  decide +kernel
def t91679 : CertTree := (.advance 1 3 t131369)
theorem t91679_ok : checkTreeNode 11 72 10 [1,6,4,0,9,0,5,3,0,2] [] [] t91679 = true := by
  dsimp only [t91679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131369_ok]
  decide +kernel
def t91678 : CertTree := (.dual 10002 [(1667,p 0x1529281493913452902946),(3333,p 0x1a294a)] [])
theorem t91678_ok : checkTreeNode 11 72 10 [1,6,4,9,0,0,5,3,0,2] [] [] t91678 = true := by
  decide +kernel
def t91677 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t91677_ok : checkTreeNode 11 72 10 [1,6,4,0,0,0,5,3,0,2] [9] [] t91677 = true := by
  decide +kernel
def t91676 : CertTree := (.branch false t131365 [(1,t131366),(3,t131367),(6,t131368)])
theorem t91676_ok : checkTreeNode 11 72 10 [1,0,4,0,7,5,0,3,6,2] [] [] t91676 = true := by
  dsimp only [t91676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131365_ok,t131366_ok,t131367_ok,t131368_ok]
  decide +kernel
def t91675 : CertTree := (.conflictDup 0 3 8 10)
theorem t91675_ok : checkTreeNode 11 72 10 [1,6,4,0,8,5,0,3,9,2] [] [] t91675 = true := by
  decide +kernel
def t91674 : CertTree := (.advance 1 3 t131364)
theorem t91674_ok : checkTreeNode 11 72 10 [1,6,4,0,8,5,9,3,0,2] [] [] t91674 = true := by
  dsimp only [t91674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131364_ok]
  decide +kernel
def t91673 : CertTree := (.conflictDup 2 4 4 6)
theorem t91673_ok : checkTreeNode 11 72 10 [1,6,4,9,8,5,0,3,0,2] [] [] t91673 = true := by
  decide +kernel
def t91672 : CertTree := (.dual 10001 [(455,p 0x54a4a0890730739468a41842082102),(909,p 0x1529282241cc1ce51a2106),(454,p 0xa94941120e61a2106),(682,p 0x2a52503c73982908)] [])
theorem t91672_ok : checkTreeNode 11 72 10 [1,6,4,0,8,5,0,3,0,2] [9] [] t91672 = true := by
  decide +kernel
def t91671 : CertTree := (.conflictDup 0 3 8 10)
theorem t91671_ok : checkTreeNode 11 72 10 [1,6,4,8,0,5,0,3,9,2] [] [] t91671 = true := by
  decide +kernel
def t91670 : CertTree := (.conflictDup 2 4 6 8)
theorem t91670_ok : checkTreeNode 11 72 10 [1,6,4,8,0,5,9,3,0,2] [] [] t91670 = true := by
  decide +kernel
def t91669 : CertTree := (.dual 10000 [(1364,p 0x2a525044839839ca),(454,p 0x1529282241cc),(682,p 0x1529281e39cc)] [])
theorem t91669_ok : checkTreeNode 11 72 10 [1,6,4,8,9,5,0,3,0,2] [] [] t91669 = true := by
  decide +kernel
def t91668 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91668_ok : checkTreeNode 11 72 10 [1,6,4,8,0,5,0,3,0,2] [9] [] t91668 = true := by
  decide +kernel
def t55452 : CertTree := (.dual 1 [(1,p 0x34529418c6)] [])
theorem t55452_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,8,3,7,2] [] [] t55452 = true := by
  decide +kernel
def t55451 : CertTree := (.advance 8 10 t91744)
theorem t55451_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,0,3,7,2] [] [] t55451 = true := by
  dsimp only [t55451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91744_ok]
  decide +kernel
def t55450 : CertTree := (.conflictDup 3 5 7 10)
theorem t55450_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,0,3,7,2] [] [] t55450 = true := by
  decide +kernel
def t55449 : CertTree := (.conflictDup 2 4 7 10)
theorem t55449_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,0,3,7,2] [] [] t55449 = true := by
  decide +kernel
def t55448 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t55448_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,0,3,7,2] [8] [] t55448 = true := by
  decide +kernel
def t55447 : CertTree := (.conflictDup 6 8 8 10)
theorem t55447_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,7,3,8,2] [] [] t55447 = true := by
  decide +kernel
def t55446 : CertTree := (.branch false t91740 [(2,t91741),(4,t91742),(8,t91743)])
theorem t55446_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,7,3,0,2] [] [] t55446 = true := by
  dsimp only [t55446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91740_ok,t91741_ok,t91742_ok,t91743_ok]
  decide +kernel
def t55445 : CertTree := (.branch false t91736 [(2,t91737),(5,t91738),(8,t91739)])
theorem t55445_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,7,3,0,2] [] [] t55445 = true := by
  dsimp only [t55445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91736_ok,t91737_ok,t91738_ok,t91739_ok]
  decide +kernel
def t55444 : CertTree := (.branch false t91732 [(4,t91733),(5,t91734),(8,t91735)])
theorem t55444_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,7,3,0,2] [] [] t55444 = true := by
  dsimp only [t55444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91732_ok,t91733_ok,t91734_ok,t91735_ok]
  decide +kernel
def t55443 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t55443_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,7,3,0,2] [8] [] t55443 = true := by
  decide +kernel
def t55442 : CertTree := (.branch false t91728 [(2,t91729),(4,t91730),(6,t91731)])
theorem t55442_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,0,3,8,2] [] [] t55442 = true := by
  dsimp only [t55442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91728_ok,t91729_ok,t91730_ok,t91731_ok]
  decide +kernel
def t55441 : CertTree := (.branch false t91724 [(2,t91725),(4,t91726),(8,t91727)])
theorem t55441_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,8,3,0,2] [] [] t55441 = true := by
  dsimp only [t55441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91724_ok,t91725_ok,t91726_ok,t91727_ok]
  decide +kernel
def t55440 : CertTree := (.branch false t91720 [(2,t91721),(6,t91722),(8,t91723)])
theorem t55440_ok : checkTreeNode 11 72 9 [1,5,0,4,8,7,0,3,0,2] [] [] t55440 = true := by
  dsimp only [t55440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91720_ok,t91721_ok,t91722_ok,t91723_ok]
  decide +kernel
def t55439 : CertTree := (.branch false t91716 [(4,t91717),(6,t91718),(8,t91719)])
theorem t55439_ok : checkTreeNode 11 72 9 [1,5,8,4,0,7,0,3,0,2] [] [] t55439 = true := by
  dsimp only [t55439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91716_ok,t91717_ok,t91718_ok,t91719_ok]
  decide +kernel
def t55438 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t55438_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,0,3,0,2] [8] [] t55438 = true := by
  decide +kernel
def t55437 : CertTree := (.conflictDup 3 5 7 9)
theorem t55437_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,0,3,8,2] [] [] t55437 = true := by
  decide +kernel
def t55436 : CertTree := (.conflictDup 3 5 6 8)
theorem t55436_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,8,3,0,2] [] [] t55436 = true := by
  decide +kernel
def t55435 : CertTree := (.branch false t91712 [(2,t91713),(6,t91714),(8,t91715)])
theorem t55435_ok : checkTreeNode 11 72 9 [1,5,0,4,7,8,0,3,0,2] [] [] t55435 = true := by
  dsimp only [t55435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91712_ok,t91713_ok,t91714_ok,t91715_ok]
  decide +kernel
def t55434 : CertTree := (.dual 10001 [(1667,p 0xa9494114463143188),(833,p 0x54a4a089a318a)] [])
theorem t55434_ok : checkTreeNode 11 72 9 [1,5,8,4,7,0,0,3,0,2] [] [] t55434 = true := by
  decide +kernel
def t55433 : CertTree := (.dual 10000 [(1081,p 0xa94941544731431882c418820c2),(270,p 0xa94941344631431882c418820c2),(541,p 0xa94941134631418c6)] [])
theorem t55433_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,0,3,0,2] [8] [] t55433 = true := by
  decide +kernel
def t55432 : CertTree := (.branch false t91707 [(1,t91708),(3,t91709),(4,t91710),(6,t91711)])
theorem t55432_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,0,3,5,2] [] [] t55432 = true := by
  dsimp only [t55432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91707_ok,t91708_ok,t91709_ok,t91710_ok,t91711_ok]
  decide +kernel
def t55431 : CertTree := (.branch false t91702 [(1,t91703),(3,t91704),(5,t91705),(6,t91706)])
theorem t55431_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,0,3,5,2] [] [] t55431 = true := by
  dsimp only [t55431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91702_ok,t91703_ok,t91704_ok,t91705_ok,t91706_ok]
  decide +kernel
def t55430 : CertTree := (.branch false t91698 [(1,t91699),(3,t91700),(8,t91701)])
theorem t55430_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,5,3,0,2] [] [] t55430 = true := by
  dsimp only [t55430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91698_ok,t91699_ok,t91700_ok,t91701_ok]
  decide +kernel
def t55429 : CertTree := (.branch false t91694 [(1,t91695),(3,t91696),(8,t91697)])
theorem t55429_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,5,3,0,2] [] [] t55429 = true := by
  dsimp only [t55429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91694_ok,t91695_ok,t91696_ok,t91697_ok]
  decide +kernel
def t55428 : CertTree := (.branch false t91690 [(1,t91691),(5,t91692),(8,t91693)])
theorem t55428_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,5,3,0,2] [] [] t55428 = true := by
  dsimp only [t55428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91690_ok,t91691_ok,t91692_ok,t91693_ok]
  decide +kernel
def t55427 : CertTree := (.branch false t91686 [(1,t91687),(4,t91688),(8,t91689)])
theorem t55427_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,5,3,0,2] [] [] t55427 = true := by
  dsimp only [t55427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91686_ok,t91687_ok,t91688_ok,t91689_ok]
  decide +kernel
def t55426 : CertTree := (.branch false t91682 [(1,t91683),(5,t91684),(8,t91685)])
theorem t55426_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,5,3,0,2] [] [] t55426 = true := by
  dsimp only [t55426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91682_ok,t91683_ok,t91684_ok,t91685_ok]
  decide +kernel
def t55425 : CertTree := (.branch false t91677 [(3,t91678),(4,t91679),(5,t91680),(8,t91681)])
theorem t55425_ok : checkTreeNode 11 72 9 [1,6,4,0,0,0,5,3,0,2] [] [] t55425 = true := by
  dsimp only [t55425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91677_ok,t91678_ok,t91679_ok,t91680_ok,t91681_ok]
  decide +kernel
def t55424 : CertTree := (.advance 7 9 t91676)
theorem t55424_ok : checkTreeNode 11 72 9 [1,0,4,0,7,5,0,3,6,2] [] [] t55424 = true := by
  dsimp only [t55424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91676_ok]
  decide +kernel
def t55423 : CertTree := (.conflictDup 5 7 7 9)
theorem t55423_ok : checkTreeNode 11 72 9 [1,0,4,0,7,5,6,3,8,2] [] [] t55423 = true := by
  decide +kernel
def t55422 : CertTree := (.conflictDup 2 4 4 6)
theorem t55422_ok : checkTreeNode 11 72 9 [1,0,4,8,7,5,6,3,0,2] [] [] t55422 = true := by
  decide +kernel
def t55421 : CertTree := (.conflictDup 0 2 6 8)
theorem t55421_ok : checkTreeNode 11 72 9 [1,8,4,0,7,5,6,3,0,2] [] [] t55421 = true := by
  decide +kernel
def t55420 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t55420_ok : checkTreeNode 11 72 9 [1,0,4,0,7,5,6,3,0,2] [8] [] t55420 = true := by
  decide +kernel
def t55419 : CertTree := (.conflictDup 4 6 6 8)
theorem t55419_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,8,3,7,2] [] [] t55419 = true := by
  decide +kernel
def t55418 : CertTree := (.conflictDup 2 4 7 10)
theorem t55418_ok : checkTreeNode 11 72 9 [1,0,4,8,6,5,0,3,7,2] [] [] t55418 = true := by
  decide +kernel
def t55417 : CertTree := (.conflictDup 0 2 8 10)
theorem t55417_ok : checkTreeNode 11 72 9 [1,8,4,0,6,5,0,3,7,2] [] [] t55417 = true := by
  decide +kernel
def t55416 : CertTree := (.dual 20 [(2,p 0x151ce60e728d14830e1882),(2,p 0x88e730b14830e1882),(1,p 0x1e39cc14840e1882)] [])
theorem t55416_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,0,3,7,2] [8] [] t55416 = true := by
  decide +kernel
def t55415 : CertTree := (.conflictDup 6 8 8 10)
theorem t55415_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,7,3,8,2] [] [] t55415 = true := by
  decide +kernel
def t55414 : CertTree := (.conflictDup 2 4 5 7)
theorem t55414_ok : checkTreeNode 11 72 9 [1,0,4,8,6,5,7,3,0,2] [] [] t55414 = true := by
  decide +kernel
def t55413 : CertTree := (.conflictDup 1 3 5 7)
theorem t55413_ok : checkTreeNode 11 72 9 [1,8,4,0,6,5,7,3,0,2] [] [] t55413 = true := by
  decide +kernel
def t55412 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t55412_ok : checkTreeNode 11 72 9 [1,0,4,0,6,5,7,3,0,2] [8] [] t55412 = true := by
  decide +kernel
def t55411 : CertTree := (.conflictDup 2 4 8 10)
theorem t55411_ok : checkTreeNode 11 72 9 [1,0,4,6,7,5,0,3,8,2] [] [] t55411 = true := by
  decide +kernel
def t55410 : CertTree := (.conflictDup 3 5 5 7)
theorem t55410_ok : checkTreeNode 11 72 9 [1,0,4,6,7,5,8,3,0,2] [] [] t55410 = true := by
  decide +kernel
def t55409 : CertTree := (.conflictDup 1 3 4 6)
theorem t55409_ok : checkTreeNode 11 72 9 [1,8,4,6,7,5,0,3,0,2] [] [] t55409 = true := by
  decide +kernel
def t55408 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55408_ok : checkTreeNode 11 72 9 [1,0,4,6,7,5,0,3,0,2] [8] [] t55408 = true := by
  decide +kernel
def t55407 : CertTree := (.conflictDup 1 3 8 10)
theorem t55407_ok : checkTreeNode 11 72 9 [1,6,4,0,0,5,0,3,8,2] [] [] t55407 = true := by
  decide +kernel
def t55406 : CertTree := (.conflictDup 0 3 6 8)
theorem t55406_ok : checkTreeNode 11 72 9 [1,6,4,0,0,5,8,3,0,2] [] [] t55406 = true := by
  decide +kernel
def t55405 : CertTree := (.branch false t91672 [(3,t91673),(6,t91674),(8,t91675)])
theorem t55405_ok : checkTreeNode 11 72 9 [1,6,4,0,8,5,0,3,0,2] [] [] t55405 = true := by
  dsimp only [t55405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91672_ok,t91673_ok,t91674_ok,t91675_ok]
  decide +kernel
def t55404 : CertTree := (.branch false t91668 [(4,t91669),(6,t91670),(8,t91671)])
theorem t55404_ok : checkTreeNode 11 72 9 [1,6,4,8,0,5,0,3,0,2] [] [] t55404 = true := by
  dsimp only [t55404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91668_ok,t91669_ok,t91670_ok,t91671_ok]
  decide +kernel
def t55403 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t55403_ok : checkTreeNode 11 72 9 [1,6,4,0,0,5,0,3,0,2] [8] [] t55403 = true := by
  decide +kernel
def t28593 : CertTree := (.branch false t55448 [(2,t55449),(4,t55450),(5,t55451),(6,t55452)])
theorem t28593_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,0,3,7,2] [] [] t28593 = true := by
  dsimp only [t28593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55448_ok,t55449_ok,t55450_ok,t55451_ok,t55452_ok]
  decide +kernel
def t28592 : CertTree := (.branch false t55443 [(2,t55444),(4,t55445),(5,t55446),(8,t55447)])
theorem t28592_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,7,3,0,2] [] [] t28592 = true := by
  dsimp only [t28592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55443_ok,t55444_ok,t55445_ok,t55446_ok,t55447_ok]
  decide +kernel
def t28591 : CertTree := (.branch false t55438 [(2,t55439),(4,t55440),(6,t55441),(8,t55442)])
theorem t28591_ok : checkTreeNode 11 72 8 [1,5,0,4,0,7,0,3,0,2] [] [] t28591 = true := by
  dsimp only [t28591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55438_ok,t55439_ok,t55440_ok,t55441_ok,t55442_ok]
  decide +kernel
def t28590 : CertTree := (.branch false t55433 [(2,t55434),(5,t55435),(6,t55436),(8,t55437)])
theorem t28590_ok : checkTreeNode 11 72 8 [1,5,0,4,7,0,0,3,0,2] [] [] t28590 = true := by
  dsimp only [t28590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55433_ok,t55434_ok,t55435_ok,t55436_ok,t55437_ok]
  decide +kernel
def t28589 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t28589_ok : checkTreeNode 11 72 8 [1,5,7,4,0,0,0,3,0,2] [] [] t28589 = true := by
  decide +kernel
def t28588 : CertTree := (.dual 16 [(2,p 0x1529282a89e31482c418820c2),(1,p 0xa94941134d14a40e18c4)] [])
theorem t28588_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,0,3,0,2] [7] [] t28588 = true := by
  decide +kernel
def t28587 : CertTree := (.advance 7 9 t55432)
theorem t28587_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,3,5,2] [] [] t28587 = true := by
  dsimp only [t28587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55432_ok]
  decide +kernel
def t28586 : CertTree := (.advance 7 9 t55431)
theorem t28586_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,3,5,2] [] [] t28586 = true := by
  dsimp only [t28586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55431_ok]
  decide +kernel
def t28585 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t28585_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,5,3,7,2] [] [] t28585 = true := by
  decide +kernel
def t28584 : CertTree := (.advance 6 8 t55430)
theorem t28584_ok : checkTreeNode 11 72 8 [1,0,4,0,7,6,5,3,0,2] [] [] t28584 = true := by
  dsimp only [t28584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55430_ok]
  decide +kernel
def t28583 : CertTree := (.conflictDup 2 4 5 7)
theorem t28583_ok : checkTreeNode 11 72 8 [1,0,4,7,0,6,5,3,0,2] [] [] t28583 = true := by
  decide +kernel
def t28582 : CertTree := (.conflictDup 0 2 6 8)
theorem t28582_ok : checkTreeNode 11 72 8 [1,7,4,0,0,6,5,3,0,2] [] [] t28582 = true := by
  decide +kernel
def t28581 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28581_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,5,3,0,2] [7] [] t28581 = true := by
  decide +kernel
def t28580 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t28580_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,5,3,7,2] [] [] t28580 = true := by
  decide +kernel
def t28579 : CertTree := (.advance 6 8 t55429)
theorem t28579_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,5,3,0,2] [] [] t28579 = true := by
  dsimp only [t28579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55429_ok]
  decide +kernel
def t28578 : CertTree := (.advance 6 8 t55428)
theorem t28578_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,5,3,0,2] [] [] t28578 = true := by
  dsimp only [t28578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55428_ok]
  decide +kernel
def t28577 : CertTree := (.conflictDup 0 2 6 8)
theorem t28577_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,5,3,0,2] [] [] t28577 = true := by
  decide +kernel
def t28576 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28576_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,5,3,0,2] [7] [] t28576 = true := by
  decide +kernel
def t28575 : CertTree := (.conflictDup 2 4 7 9)
theorem t28575_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,5,3,7,2] [] [] t28575 = true := by
  decide +kernel
def t28574 : CertTree := (.advance 6 8 t55427)
theorem t28574_ok : checkTreeNode 11 72 8 [1,0,4,6,0,7,5,3,0,2] [] [] t28574 = true := by
  dsimp only [t28574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55427_ok]
  decide +kernel
def t28573 : CertTree := (.advance 6 8 t55426)
theorem t28573_ok : checkTreeNode 11 72 8 [1,0,4,6,7,0,5,3,0,2] [] [] t28573 = true := by
  dsimp only [t28573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55426_ok]
  decide +kernel
def t28572 : CertTree := (.conflictDup 0 2 6 8)
theorem t28572_ok : checkTreeNode 11 72 8 [1,7,4,6,0,0,5,3,0,2] [] [] t28572 = true := by
  decide +kernel
def t28571 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t28571_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,5,3,0,2] [7] [] t28571 = true := by
  decide +kernel
def t28570 : CertTree := (.advance 6 8 t55425)
theorem t28570_ok : checkTreeNode 11 72 8 [1,6,4,0,0,0,5,3,0,2] [] [] t28570 = true := by
  dsimp only [t28570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55425_ok]
  decide +kernel
def t28569 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t28569_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,7,3,6,2] [] [] t28569 = true := by
  decide +kernel
def t28568 : CertTree := (.advance 8 10 t55424)
theorem t28568_ok : checkTreeNode 11 72 8 [1,0,4,0,7,5,0,3,6,2] [] [] t28568 = true := by
  dsimp only [t28568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55424_ok]
  decide +kernel
def t28567 : CertTree := (.conflictDup 2 4 7 10)
theorem t28567_ok : checkTreeNode 11 72 8 [1,0,4,7,0,5,0,3,6,2] [] [] t28567 = true := by
  decide +kernel
def t28566 : CertTree := (.conflictDup 0 2 8 10)
theorem t28566_ok : checkTreeNode 11 72 8 [1,7,4,0,0,5,0,3,6,2] [] [] t28566 = true := by
  decide +kernel
def t28565 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t28565_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,0,3,6,2] [7] [] t28565 = true := by
  decide +kernel
def t28564 : CertTree := (.conflictDup 6 8 8 10)
theorem t28564_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,6,3,7,2] [] [] t28564 = true := by
  decide +kernel
def t28563 : CertTree := (.branch false t55420 [(1,t55421),(3,t55422),(8,t55423)])
theorem t28563_ok : checkTreeNode 11 72 8 [1,0,4,0,7,5,6,3,0,2] [] [] t28563 = true := by
  dsimp only [t28563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55420_ok,t55421_ok,t55422_ok,t55423_ok]
  decide +kernel
def t28562 : CertTree := (.conflictDup 2 4 5 7)
theorem t28562_ok : checkTreeNode 11 72 8 [1,0,4,7,0,5,6,3,0,2] [] [] t28562 = true := by
  decide +kernel
def t28561 : CertTree := (.conflictDup 1 3 5 7)
theorem t28561_ok : checkTreeNode 11 72 8 [1,7,4,0,0,5,6,3,0,2] [] [] t28561 = true := by
  decide +kernel
def t28560 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28560_ok : checkTreeNode 11 72 8 [1,0,4,0,0,5,6,3,0,2] [7] [] t28560 = true := by
  decide +kernel
def t28559 : CertTree := (.branch false t55416 [(1,t55417),(3,t55418),(6,t55419)])
theorem t28559_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,0,3,7,2] [] [] t28559 = true := by
  dsimp only [t28559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55416_ok,t55417_ok,t55418_ok,t55419_ok]
  decide +kernel
def t28558 : CertTree := (.branch false t55412 [(1,t55413),(3,t55414),(8,t55415)])
theorem t28558_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,7,3,0,2] [] [] t28558 = true := by
  dsimp only [t28558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55412_ok,t55413_ok,t55414_ok,t55415_ok]
  decide +kernel
def t28557 : CertTree := (.conflictDup 2 4 4 6)
theorem t28557_ok : checkTreeNode 11 72 8 [1,0,4,7,6,5,0,3,0,2] [] [] t28557 = true := by
  decide +kernel
def t28556 : CertTree := (.conflictDup 1 3 4 6)
theorem t28556_ok : checkTreeNode 11 72 8 [1,7,4,0,6,5,0,3,0,2] [] [] t28556 = true := by
  decide +kernel
def t28555 : CertTree := (.dual 16 [(2,p 0xa94941520e60e728d1483122082),(1,p 0x1529281e39cc14840e1882)] [])
theorem t28555_ok : checkTreeNode 11 72 8 [1,0,4,0,6,5,0,3,0,2] [7] [] t28555 = true := by
  decide +kernel
def t28554 : CertTree := (.conflictDup 2 4 7 9)
theorem t28554_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,0,3,7,2] [] [] t28554 = true := by
  decide +kernel
def t28553 : CertTree := (.conflictDup 2 4 6 8)
theorem t28553_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,7,3,0,2] [] [] t28553 = true := by
  decide +kernel
def t28552 : CertTree := (.branch false t55408 [(1,t55409),(6,t55410),(8,t55411)])
theorem t28552_ok : checkTreeNode 11 72 8 [1,0,4,6,7,5,0,3,0,2] [] [] t28552 = true := by
  dsimp only [t28552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55408_ok,t55409_ok,t55410_ok,t55411_ok]
  decide +kernel
def t28551 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t28551_ok : checkTreeNode 11 72 8 [1,7,4,6,0,5,0,3,0,2] [] [] t28551 = true := by
  decide +kernel
def t28550 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28550_ok : checkTreeNode 11 72 8 [1,0,4,6,0,5,0,3,0,2] [7] [] t28550 = true := by
  decide +kernel
def t28549 : CertTree := (.branch false t55403 [(3,t55404),(4,t55405),(6,t55406),(8,t55407)])
theorem t28549_ok : checkTreeNode 11 72 8 [1,6,4,0,0,5,0,3,0,2] [] [] t28549 = true := by
  dsimp only [t28549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55403_ok,t55404_ok,t55405_ok,t55406_ok,t55407_ok]
  decide +kernel
def t11924 : CertTree := (.branch false t28588 [(2,t28589),(4,t28590),(5,t28591),(6,t28592),(8,t28593)])
theorem t11924_ok : checkTreeNode 11 72 7 [1,5,0,4,0,0,0,3,0,2] [] [] t11924 = true := by
  dsimp only [t11924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28588_ok,t28589_ok,t28590_ok,t28591_ok,t28592_ok,t28593_ok]
  decide +kernel
def t11923 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t11923_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,6,3,5,2] [] [] t11923 = true := by
  decide +kernel
def t11922 : CertTree := (.advance 8 10 t28587)
theorem t11922_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,0,3,5,2] [] [] t11922 = true := by
  dsimp only [t11922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28587_ok]
  decide +kernel
def t11921 : CertTree := (.advance 8 10 t28586)
theorem t11921_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,0,3,5,2] [] [] t11921 = true := by
  dsimp only [t11921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28586_ok]
  decide +kernel
def t11920 : CertTree := (.conflictDup 2 4 7 10)
theorem t11920_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,0,3,5,2] [] [] t11920 = true := by
  decide +kernel
def t11919 : CertTree := (.conflictDup 0 2 8 10)
theorem t11919_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,0,3,5,2] [] [] t11919 = true := by
  decide +kernel
def t11918 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t11918_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,3,5,2] [6] [] t11918 = true := by
  decide +kernel
def t11917 : CertTree := (.conflictDup 6 8 8 10)
theorem t11917_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,5,3,6,2] [] [] t11917 = true := by
  decide +kernel
def t11916 : CertTree := (.branch false t28581 [(1,t28582),(3,t28583),(4,t28584),(8,t28585)])
theorem t11916_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,5,3,0,2] [] [] t11916 = true := by
  dsimp only [t11916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28581_ok,t28582_ok,t28583_ok,t28584_ok,t28585_ok]
  decide +kernel
def t11915 : CertTree := (.branch false t28576 [(1,t28577),(3,t28578),(5,t28579),(8,t28580)])
theorem t11915_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,5,3,0,2] [] [] t11915 = true := by
  dsimp only [t11915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28576_ok,t28577_ok,t28578_ok,t28579_ok,t28580_ok]
  decide +kernel
def t11914 : CertTree := (.branch false t28571 [(1,t28572),(4,t28573),(5,t28574),(8,t28575)])
theorem t11914_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,5,3,0,2] [] [] t11914 = true := by
  dsimp only [t11914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28571_ok,t28572_ok,t28573_ok,t28574_ok,t28575_ok]
  decide +kernel
def t11913 : CertTree := (.advance 0 2 t28570)
theorem t11913_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,5,3,0,2] [] [] t11913 = true := by
  dsimp only [t11913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28570_ok]
  decide +kernel
def t11912 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t11912_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,5,3,0,2] [6] [] t11912 = true := by
  decide +kernel
def t11911 : CertTree := (.branch false t28565 [(1,t28566),(3,t28567),(4,t28568),(6,t28569)])
theorem t11911_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,0,3,6,2] [] [] t11911 = true := by
  dsimp only [t11911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28565_ok,t28566_ok,t28567_ok,t28568_ok,t28569_ok]
  decide +kernel
def t11910 : CertTree := (.branch false t28560 [(1,t28561),(3,t28562),(4,t28563),(8,t28564)])
theorem t11910_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,6,3,0,2] [] [] t11910 = true := by
  dsimp only [t11910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28560_ok,t28561_ok,t28562_ok,t28563_ok,t28564_ok]
  decide +kernel
def t11909 : CertTree := (.branch false t28555 [(1,t28556),(3,t28557),(6,t28558),(8,t28559)])
theorem t11909_ok : checkTreeNode 11 72 7 [1,0,4,0,6,5,0,3,0,2] [] [] t11909 = true := by
  dsimp only [t11909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28555_ok,t28556_ok,t28557_ok,t28558_ok,t28559_ok]
  decide +kernel
def t11908 : CertTree := (.branch false t28550 [(1,t28551),(4,t28552),(6,t28553),(8,t28554)])
theorem t11908_ok : checkTreeNode 11 72 7 [1,0,4,6,0,5,0,3,0,2] [] [] t11908 = true := by
  dsimp only [t11908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28550_ok,t28551_ok,t28552_ok,t28553_ok,t28554_ok]
  decide +kernel
def t11907 : CertTree := (.advance 0 2 t28549)
theorem t11907_ok : checkTreeNode 11 72 7 [1,6,4,0,0,5,0,3,0,2] [] [] t11907 = true := by
  dsimp only [t11907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28549_ok]
  decide +kernel
def t11906 : CertTree := (.dual 16 [(2,p 0x1529282a41cc3cd1483122082),(1,p 0x54a4a078e730d14840e1882)] [])
theorem t11906_ok : checkTreeNode 11 72 7 [1,0,4,0,0,5,0,3,0,2] [6] [] t11906 = true := by
  decide +kernel
def t3762 : CertTree := (.advance 0 2 t11924)
theorem t3762_ok : checkTreeNode 11 72 6 [1,5,0,4,0,0,0,3,0,2] [] [] t3762 = true := by
  dsimp only [t3762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11924_ok]
  decide +kernel
def t3761 : CertTree := (.dual 9999 [(1304,p 0x2a52505513c62905922082),(435,p 0x2a4a503cd34629048a1082),(435,p 0x52523cd14a50a1082)] [])
theorem t3761_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,0,3,0,2] [5] [] t3761 = true := by
  decide +kernel
def t3760 : CertTree := (.branch false t11918 [(1,t11919),(3,t11920),(4,t11921),(5,t11922),(6,t11923)])
theorem t3760_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,0,3,5,2] [] [] t3760 = true := by
  dsimp only [t3760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11918_ok,t11919_ok,t11920_ok,t11921_ok,t11922_ok,t11923_ok]
  decide +kernel
def t3759 : CertTree := (.branch false t11912 [(1,t11913),(3,t11914),(4,t11915),(5,t11916),(8,t11917)])
theorem t3759_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,5,3,0,2] [] [] t3759 = true := by
  dsimp only [t3759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11912_ok,t11913_ok,t11914_ok,t11915_ok,t11916_ok,t11917_ok]
  decide +kernel
def t3758 : CertTree := (.branch false t11906 [(1,t11907),(3,t11908),(4,t11909),(6,t11910),(8,t11911)])
theorem t3758_ok : checkTreeNode 11 72 6 [1,0,4,0,0,5,0,3,0,2] [] [] t3758 = true := by
  dsimp only [t3758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11906_ok,t11907_ok,t11908_ok,t11909_ok,t11910_ok,t11911_ok]
  decide +kernel
end Pure11L72
