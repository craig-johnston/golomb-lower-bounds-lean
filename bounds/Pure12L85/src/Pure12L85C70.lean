import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202736 : CertTree := (.conflictDup 6 8 8 11)
theorem t202736_ok : checkTreeNode 12 85 15 [1,9,12,7,0,4,2,14,5,8,3] [] [] t202736 = true := by
  decide +kernel
def t202735 : CertTree := (.conflictDup 1 3 3 5)
theorem t202735_ok : checkTreeNode 12 85 15 [1,9,12,7,14,4,2,0,5,8,3] [] [] t202735 = true := by
  decide +kernel
def t202734 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202734_ok : checkTreeNode 12 85 15 [1,9,12,7,0,4,2,0,5,8,3] [14] [] t202734 = true := by
  decide +kernel
def t189367 : CertTree := (.conflictDup 0 4 7 11)
theorem t189367_ok : checkTreeNode 12 85 14 [1,10,12,7,0,4,2,13,9,5,3] [] [] t189367 = true := by
  decide +kernel
def t189366 : CertTree := (.conflictDup 4 6 8 11)
theorem t189366_ok : checkTreeNode 12 85 14 [1,10,12,7,13,4,2,0,9,5,3] [] [] t189366 = true := by
  decide +kernel
def t189365 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189365_ok : checkTreeNode 12 85 14 [1,10,12,7,0,4,2,0,9,5,3] [13] [] t189365 = true := by
  decide +kernel
def t189364 : CertTree := (.conflictDup 6 8 8 10)
theorem t189364_ok : checkTreeNode 12 85 14 [1,11,9,7,0,4,2,13,10,5,3] [] [] t189364 = true := by
  decide +kernel
def t189363 : CertTree := (.conflictDup 1 3 3 5)
theorem t189363_ok : checkTreeNode 12 85 14 [1,11,9,7,13,4,2,0,10,5,3] [] [] t189363 = true := by
  decide +kernel
def t189362 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189362_ok : checkTreeNode 12 85 14 [1,11,9,7,0,4,2,0,10,5,3] [13] [] t189362 = true := by
  decide +kernel
def t189361 : CertTree := (.branch false t202734 [(4,t202735),(7,t202736)])
theorem t189361_ok : checkTreeNode 12 85 14 [1,9,12,7,0,4,2,0,5,8,3] [] [] t189361 = true := by
  dsimp only [t189361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202734_ok,t202735_ok,t202736_ok]
  decide +kernel
def t189360 : CertTree := (.conflictDup 1 3 7 9)
theorem t189360_ok : checkTreeNode 12 85 14 [1,7,11,10,0,4,2,13,5,9,3] [] [] t189360 = true := by
  decide +kernel
def t189359 : CertTree := (.conflictDup 4 6 8 11)
theorem t189359_ok : checkTreeNode 12 85 14 [1,7,11,10,13,4,2,0,5,9,3] [] [] t189359 = true := by
  decide +kernel
def t189358 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189358_ok : checkTreeNode 12 85 14 [1,7,11,10,0,4,2,0,5,9,3] [13] [] t189358 = true := by
  decide +kernel
def t189357 : CertTree := (.conflictDup 6 8 8 10)
theorem t189357_ok : checkTreeNode 12 85 14 [1,11,5,9,0,4,2,13,8,7,3] [] [] t189357 = true := by
  decide +kernel
def t189356 : CertTree := (.conflictDup 0 3 4 6)
theorem t189356_ok : checkTreeNode 12 85 14 [1,11,5,9,13,4,2,0,8,7,3] [] [] t189356 = true := by
  decide +kernel
def t189355 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189355_ok : checkTreeNode 12 85 14 [1,11,5,9,0,4,2,0,8,7,3] [13] [] t189355 = true := by
  decide +kernel
def t162926 : CertTree := (.conflictDup 6 8 8 10)
theorem t162926_ok : checkTreeNode 12 85 13 [1,10,0,7,0,4,2,12,9,5,3] [] [] t162926 = true := by
  decide +kernel
def t162925 : CertTree := (.dual 15 [(1,p 0x172d0716830941442083c718830c2)] [])
theorem t162925_ok : checkTreeNode 12 85 13 [1,10,0,7,12,4,2,0,9,5,3] [] [] t162925 = true := by
  decide +kernel
def t162924 : CertTree := (.branch false t189365 [(4,t189366),(7,t189367)])
theorem t162924_ok : checkTreeNode 12 85 13 [1,10,12,7,0,4,2,0,9,5,3] [] [] t162924 = true := by
  dsimp only [t162924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189365_ok,t189366_ok,t189367_ok]
  decide +kernel
def t162923 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162923_ok : checkTreeNode 12 85 13 [1,10,0,7,0,4,2,0,9,5,3] [12] [] t162923 = true := by
  decide +kernel
def t162922 : CertTree := (.branch false t189362 [(4,t189363),(7,t189364)])
theorem t162922_ok : checkTreeNode 12 85 13 [1,11,9,7,0,4,2,0,10,5,3] [] [] t162922 = true := by
  dsimp only [t162922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189362_ok,t189363_ok,t189364_ok]
  decide +kernel
def t162921 : CertTree := (.conflictDup 0 3 8 11)
theorem t162921_ok : checkTreeNode 12 85 13 [1,10,9,7,0,4,2,0,12,5,3] [] [] t162921 = true := by
  decide +kernel
def t162920 : CertTree := (.dual 49 [(1,p 0x2e5a502d2716931320a41051872883942),(3,p 0xb96940b49c5a4c4472903946)] [])
theorem t162920_ok : checkTreeNode 12 85 13 [1,10,9,7,0,4,2,12,0,5,3] [] [] t162920 = true := by
  decide +kernel
def t162919 : CertTree := (.conflictDup 2 4 4 6)
theorem t162919_ok : checkTreeNode 12 85 13 [1,10,9,7,12,4,2,0,0,5,3] [] [] t162919 = true := by
  decide +kernel
def t162918 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162918_ok : checkTreeNode 12 85 13 [1,10,9,7,0,4,2,0,0,5,3] [12] [] t162918 = true := by
  decide +kernel
def t162917 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t162917_ok : checkTreeNode 12 85 13 [1,9,0,7,0,4,2,12,11,5,3] [] [] t162917 = true := by
  decide +kernel
def t162916 : CertTree := (.conflictDup 3 5 8 11)
theorem t162916_ok : checkTreeNode 12 85 13 [1,9,0,7,12,4,2,0,11,5,3] [] [] t162916 = true := by
  decide +kernel
def t162915 : CertTree := (.conflictDup 2 4 8 11)
theorem t162915_ok : checkTreeNode 12 85 13 [1,9,12,7,0,4,2,0,11,5,3] [] [] t162915 = true := by
  decide +kernel
def t162914 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162914_ok : checkTreeNode 12 85 13 [1,9,0,7,0,4,2,0,11,5,3] [12] [] t162914 = true := by
  decide +kernel
def t162913 : CertTree := (.conflictDup 1 3 8 11)
theorem t162913_ok : checkTreeNode 12 85 13 [1,9,11,7,0,4,2,0,12,5,3] [] [] t162913 = true := by
  decide +kernel
def t162912 : CertTree := (.conflictDup 2 4 5 8)
theorem t162912_ok : checkTreeNode 12 85 13 [1,9,11,7,0,4,2,12,0,5,3] [] [] t162912 = true := by
  decide +kernel
def t162911 : CertTree := (.conflictDup 2 4 4 7)
theorem t162911_ok : checkTreeNode 12 85 13 [1,9,11,7,12,4,2,0,0,5,3] [] [] t162911 = true := by
  decide +kernel
def t162910 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162910_ok : checkTreeNode 12 85 13 [1,9,11,7,0,4,2,0,0,5,3] [12] [] t162910 = true := by
  decide +kernel
def t162909 : CertTree := (.conflictDup 1 3 8 10)
theorem t162909_ok : checkTreeNode 12 85 13 [1,10,7,9,0,4,2,0,12,5,3] [] [] t162909 = true := by
  decide +kernel
def t162908 : CertTree := (.conflictDup 0 3 5 8)
theorem t162908_ok : checkTreeNode 12 85 13 [1,10,7,9,0,4,2,12,0,5,3] [] [] t162908 = true := by
  decide +kernel
def t162907 : CertTree := (.conflictDup 0 3 4 7)
theorem t162907_ok : checkTreeNode 12 85 13 [1,10,7,9,12,4,2,0,0,5,3] [] [] t162907 = true := by
  decide +kernel
def t162906 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162906_ok : checkTreeNode 12 85 13 [1,10,7,9,0,4,2,0,0,5,3] [12] [] t162906 = true := by
  decide +kernel
def t162905 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162905_ok : checkTreeNode 12 85 13 [1,9,0,7,0,4,2,12,5,8,3] [] [] t162905 = true := by
  decide +kernel
def t162904 : CertTree := (.conflictDup 4 6 8 11)
theorem t162904_ok : checkTreeNode 12 85 13 [1,9,0,7,12,4,2,0,5,8,3] [] [] t162904 = true := by
  decide +kernel
def t162903 : CertTree := (.advance 8 10 t189361)
theorem t162903_ok : checkTreeNode 12 85 13 [1,9,12,7,0,4,2,0,5,8,3] [] [] t162903 = true := by
  dsimp only [t162903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189361_ok]
  decide +kernel
def t162902 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162902_ok : checkTreeNode 12 85 13 [1,9,0,7,0,4,2,0,5,8,3] [12] [] t162902 = true := by
  decide +kernel
def t162901 : CertTree := (.branch false t189358 [(4,t189359),(7,t189360)])
theorem t162901_ok : checkTreeNode 12 85 13 [1,7,11,10,0,4,2,0,5,9,3] [] [] t162901 = true := by
  dsimp only [t162901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189358_ok,t189359_ok,t189360_ok]
  decide +kernel
def t162900 : CertTree := (.conflictDup 5 8 8 11)
theorem t162900_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,2,12,5,10,3] [] [] t162900 = true := by
  decide +kernel
def t162899 : CertTree := (.conflictDup 4 7 8 11)
theorem t162899_ok : checkTreeNode 12 85 13 [1,7,9,11,12,4,2,0,5,10,3] [] [] t162899 = true := by
  decide +kernel
def t162898 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t162898_ok : checkTreeNode 12 85 13 [1,7,9,11,0,4,2,0,5,10,3] [12] [] t162898 = true := by
  decide +kernel
def t162897 : CertTree := (.branch false t189355 [(4,t189356),(7,t189357)])
theorem t162897_ok : checkTreeNode 12 85 13 [1,11,5,9,0,4,2,0,8,7,3] [] [] t162897 = true := by
  dsimp only [t162897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189355_ok,t189356_ok,t189357_ok]
  decide +kernel
def t125006 : CertTree := (.branch false t162923 [(2,t162924),(4,t162925),(7,t162926)])
theorem t125006_ok : checkTreeNode 12 85 12 [1,10,0,7,0,4,2,0,9,5,3] [] [] t125006 = true := by
  dsimp only [t125006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162923_ok,t162924_ok,t162925_ok,t162926_ok]
  decide +kernel
def t125005 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125005_ok : checkTreeNode 12 85 12 [1,0,9,7,0,4,2,11,10,5,3] [] [] t125005 = true := by
  decide +kernel
def t125004 : CertTree := (.conflictDup 3 5 8 11)
theorem t125004_ok : checkTreeNode 12 85 12 [1,0,9,7,11,4,2,0,10,5,3] [] [] t125004 = true := by
  decide +kernel
def t125003 : CertTree := (.advance 0 2 t162922)
theorem t125003_ok : checkTreeNode 12 85 12 [1,11,9,7,0,4,2,0,10,5,3] [] [] t125003 = true := by
  dsimp only [t125003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162922_ok]
  decide +kernel
def t125002 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t125002_ok : checkTreeNode 12 85 12 [1,0,9,7,0,4,2,0,10,5,3] [11] [] t125002 = true := by
  decide +kernel
def t125001 : CertTree := (.branch false t162918 [(4,t162919),(7,t162920),(8,t162921)])
theorem t125001_ok : checkTreeNode 12 85 12 [1,10,9,7,0,4,2,0,0,5,3] [] [] t125001 = true := by
  dsimp only [t125001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162918_ok,t162919_ok,t162920_ok,t162921_ok]
  decide +kernel
def t125000 : CertTree := (.branch false t162914 [(2,t162915),(4,t162916),(7,t162917)])
theorem t125000_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,2,0,11,5,3] [] [] t125000 = true := by
  dsimp only [t125000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162914_ok,t162915_ok,t162916_ok,t162917_ok]
  decide +kernel
def t124999 : CertTree := (.dual 9996 [(333,p 0x5cb4a05a4e2d262241483c618830c2),(500,p 0x5cb4a05a4e2d2622414834418820c2),(1667,p 0x18c6)] [])
theorem t124999_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,2,11,0,5,3] [] [] t124999 = true := by
  decide +kernel
def t124998 : CertTree := (.dual 9997 [(141,p 0x5d72d0716830941442083c718838c2),(422,p 0x5d72d0716830841442083c718838c2),(141,p 0x5d72d0716830841442083c518828c2)] [])
theorem t124998_ok : checkTreeNode 12 85 12 [1,9,0,7,11,4,2,0,0,5,3] [] [] t124998 = true := by
  decide +kernel
def t124997 : CertTree := (.branch false t162910 [(4,t162911),(7,t162912),(8,t162913)])
theorem t124997_ok : checkTreeNode 12 85 12 [1,9,11,7,0,4,2,0,0,5,3] [] [] t124997 = true := by
  dsimp only [t124997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162910_ok,t162911_ok,t162912_ok,t162913_ok]
  decide +kernel
def t124996 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124996_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,2,0,0,5,3] [11] [] t124996 = true := by
  decide +kernel
def t124995 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124995_ok : checkTreeNode 12 85 12 [1,0,7,9,0,4,2,11,10,5,3] [] [] t124995 = true := by
  decide +kernel
def t124994 : CertTree := (.conflictDup 4 6 8 10)
theorem t124994_ok : checkTreeNode 12 85 12 [1,0,7,9,11,4,2,0,10,5,3] [] [] t124994 = true := by
  decide +kernel
def t124993 : CertTree := (.conflictDup 1 3 8 11)
theorem t124993_ok : checkTreeNode 12 85 12 [1,11,7,9,0,4,2,0,10,5,3] [] [] t124993 = true := by
  decide +kernel
def t124992 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124992_ok : checkTreeNode 12 85 12 [1,0,7,9,0,4,2,0,10,5,3] [11] [] t124992 = true := by
  decide +kernel
def t124991 : CertTree := (.branch false t162906 [(4,t162907),(7,t162908),(8,t162909)])
theorem t124991_ok : checkTreeNode 12 85 12 [1,10,7,9,0,4,2,0,0,5,3] [] [] t124991 = true := by
  dsimp only [t124991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162906_ok,t162907_ok,t162908_ok,t162909_ok]
  decide +kernel
def t124990 : CertTree := (.branch false t162902 [(2,t162903),(4,t162904),(7,t162905)])
theorem t124990_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,2,0,5,8,3] [] [] t124990 = true := by
  dsimp only [t124990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162902_ok,t162903_ok,t162904_ok,t162905_ok]
  decide +kernel
def t124989 : CertTree := (.conflictDup 5 8 8 11)
theorem t124989_ok : checkTreeNode 12 85 12 [1,7,0,10,0,4,2,11,5,9,3] [] [] t124989 = true := by
  decide +kernel
def t124988 : CertTree := (.conflictDup 4 7 8 11)
theorem t124988_ok : checkTreeNode 12 85 12 [1,7,0,10,11,4,2,0,5,9,3] [] [] t124988 = true := by
  decide +kernel
def t124987 : CertTree := (.advance 9 11 t162901)
theorem t124987_ok : checkTreeNode 12 85 12 [1,7,11,10,0,4,2,0,5,9,3] [] [] t124987 = true := by
  dsimp only [t124987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162901_ok]
  decide +kernel
def t124986 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124986_ok : checkTreeNode 12 85 12 [1,7,0,10,0,4,2,0,5,9,3] [11] [] t124986 = true := by
  decide +kernel
def t124985 : CertTree := (.conflictDup 6 8 9 11)
theorem t124985_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,2,11,5,10,3] [] [] t124985 = true := by
  decide +kernel
def t124984 : CertTree := (.conflictDup 4 6 8 10)
theorem t124984_ok : checkTreeNode 12 85 12 [1,7,9,0,11,4,2,0,5,10,3] [] [] t124984 = true := by
  decide +kernel
def t124983 : CertTree := (.branch false t162898 [(4,t162899),(7,t162900)])
theorem t124983_ok : checkTreeNode 12 85 12 [1,7,9,11,0,4,2,0,5,10,3] [] [] t124983 = true := by
  dsimp only [t124983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162898_ok,t162899_ok,t162900_ok]
  decide +kernel
def t124982 : CertTree := (.dual 48 [(2,p 0x2e5a0e25062278c41852082902),(1,p 0x2e4a0e21061e68a41842082102),(2,p 0x2e420e21061e68841842082102),(3,p 0x1121071a2908),(1,p 0x2108162108)] [])
theorem t124982_ok : checkTreeNode 12 85 12 [1,7,9,0,0,4,2,0,5,10,3] [11] [] t124982 = true := by
  decide +kernel
def t124981 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124981_ok : checkTreeNode 12 85 12 [1,0,5,9,0,4,2,11,8,7,3] [] [] t124981 = true := by
  decide +kernel
def t124980 : CertTree := (.conflictDup 4 6 8 10)
theorem t124980_ok : checkTreeNode 12 85 12 [1,0,5,9,11,4,2,0,8,7,3] [] [] t124980 = true := by
  decide +kernel
def t124979 : CertTree := (.advance 0 2 t162897)
theorem t124979_ok : checkTreeNode 12 85 12 [1,11,5,9,0,4,2,0,8,7,3] [] [] t124979 = true := by
  dsimp only [t124979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162897_ok]
  decide +kernel
def t124978 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124978_ok : checkTreeNode 12 85 12 [1,0,5,9,0,4,2,0,8,7,3] [11] [] t124978 = true := by
  decide +kernel
def t88106 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t88106_ok : checkTreeNode 12 85 11 [1,0,0,7,0,4,2,10,9,5,3] [] [] t88106 = true := by
  decide +kernel
def t88105 : CertTree := (.conflictDup 3 5 8 11)
theorem t88105_ok : checkTreeNode 12 85 11 [1,0,0,7,10,4,2,0,9,5,3] [] [] t88105 = true := by
  decide +kernel
def t88104 : CertTree := (.conflictDup 2 4 8 11)
theorem t88104_ok : checkTreeNode 12 85 11 [1,0,10,7,0,4,2,0,9,5,3] [] [] t88104 = true := by
  decide +kernel
def t88103 : CertTree := (.advance 0 2 t125006)
theorem t88103_ok : checkTreeNode 12 85 11 [1,10,0,7,0,4,2,0,9,5,3] [] [] t88103 = true := by
  dsimp only [t88103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125006_ok]
  decide +kernel
def t88102 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t88102_ok : checkTreeNode 12 85 11 [1,0,0,7,0,4,2,0,9,5,3] [10] [] t88102 = true := by
  decide +kernel
def t88101 : CertTree := (.branch false t125002 [(1,t125003),(4,t125004),(7,t125005)])
theorem t88101_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,2,0,10,5,3] [] [] t88101 = true := by
  dsimp only [t88101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125002_ok,t125003_ok,t125004_ok,t125005_ok]
  decide +kernel
def t88100 : CertTree := (.conflictDup 2 4 5 8)
theorem t88100_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,2,10,0,5,3] [] [] t88100 = true := by
  decide +kernel
def t88099 : CertTree := (.conflictDup 2 4 4 7)
theorem t88099_ok : checkTreeNode 12 85 11 [1,0,9,7,10,4,2,0,0,5,3] [] [] t88099 = true := by
  decide +kernel
def t88098 : CertTree := (.advance 0 2 t125001)
theorem t88098_ok : checkTreeNode 12 85 11 [1,10,9,7,0,4,2,0,0,5,3] [] [] t88098 = true := by
  dsimp only [t88098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125001_ok]
  decide +kernel
def t88097 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t88097_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,2,0,0,5,3] [10] [] t88097 = true := by
  decide +kernel
def t88096 : CertTree := (.branch false t124996 [(2,t124997),(4,t124998),(7,t124999),(8,t125000)])
theorem t88096_ok : checkTreeNode 12 85 11 [1,9,0,7,0,4,2,0,0,5,3] [] [] t88096 = true := by
  dsimp only [t88096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124996_ok,t124997_ok,t124998_ok,t124999_ok,t125000_ok]
  decide +kernel
def t88095 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t88095_ok : checkTreeNode 12 85 11 [1,0,7,0,0,4,2,10,9,5,3] [] [] t88095 = true := by
  decide +kernel
def t88094 : CertTree := (.conflictDup 4 6 8 10)
theorem t88094_ok : checkTreeNode 12 85 11 [1,0,7,0,10,4,2,0,9,5,3] [] [] t88094 = true := by
  decide +kernel
def t88093 : CertTree := (.conflictDup 2 4 8 11)
theorem t88093_ok : checkTreeNode 12 85 11 [1,0,7,10,0,4,2,0,9,5,3] [] [] t88093 = true := by
  decide +kernel
def t88092 : CertTree := (.conflictDup 1 3 8 11)
theorem t88092_ok : checkTreeNode 12 85 11 [1,10,7,0,0,4,2,0,9,5,3] [] [] t88092 = true := by
  decide +kernel
def t88091 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t88091_ok : checkTreeNode 12 85 11 [1,0,7,0,0,4,2,0,9,5,3] [10] [] t88091 = true := by
  decide +kernel
def t88090 : CertTree := (.branch false t124992 [(1,t124993),(4,t124994),(7,t124995)])
theorem t88090_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,2,0,10,5,3] [] [] t88090 = true := by
  dsimp only [t88090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124992_ok,t124993_ok,t124994_ok,t124995_ok]
  decide +kernel
def t88089 : CertTree := (.conflictDup 2 4 5 8)
theorem t88089_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,2,10,0,5,3] [] [] t88089 = true := by
  decide +kernel
def t88088 : CertTree := (.conflictDup 2 4 4 7)
theorem t88088_ok : checkTreeNode 12 85 11 [1,0,7,9,10,4,2,0,0,5,3] [] [] t88088 = true := by
  decide +kernel
def t88087 : CertTree := (.advance 0 2 t124991)
theorem t88087_ok : checkTreeNode 12 85 11 [1,10,7,9,0,4,2,0,0,5,3] [] [] t88087 = true := by
  dsimp only [t88087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124991_ok]
  decide +kernel
def t88086 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t88086_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,2,0,0,5,3] [10] [] t88086 = true := by
  decide +kernel
def t88085 : CertTree := (.advance 9 11 t124990)
theorem t88085_ok : checkTreeNode 12 85 11 [1,9,0,7,0,4,2,0,5,8,3] [] [] t88085 = true := by
  dsimp only [t88085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124990_ok]
  decide +kernel
def t88084 : CertTree := (.conflictDup 1 3 8 10)
theorem t88084_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,2,0,5,10,3] [] [] t88084 = true := by
  decide +kernel
def t88083 : CertTree := (.conflictDup 1 3 7 9)
theorem t88083_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,2,10,5,0,3] [] [] t88083 = true := by
  decide +kernel
def t88082 : CertTree := (.conflictDup 0 3 4 7)
theorem t88082_ok : checkTreeNode 12 85 11 [1,8,7,0,10,4,2,0,5,0,3] [] [] t88082 = true := by
  decide +kernel
def t88081 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t88081_ok : checkTreeNode 12 85 11 [1,8,7,10,0,4,2,0,5,0,3] [] [] t88081 = true := by
  decide +kernel
def t88080 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t88080_ok : checkTreeNode 12 85 11 [1,8,7,0,0,4,2,0,5,0,3] [10] [] t88080 = true := by
  decide +kernel
def t88079 : CertTree := (.conflictDup 6 8 9 11)
theorem t88079_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,2,10,5,9,3] [] [] t88079 = true := by
  decide +kernel
def t88078 : CertTree := (.conflictDup 4 6 8 10)
theorem t88078_ok : checkTreeNode 12 85 11 [1,7,0,0,10,4,2,0,5,9,3] [] [] t88078 = true := by
  decide +kernel
def t88077 : CertTree := (.branch false t124986 [(2,t124987),(4,t124988),(7,t124989)])
theorem t88077_ok : checkTreeNode 12 85 11 [1,7,0,10,0,4,2,0,5,9,3] [] [] t88077 = true := by
  dsimp only [t88077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124986_ok,t124987_ok,t124988_ok,t124989_ok]
  decide +kernel
def t88076 : CertTree := (.conflictDup 1 3 8 11)
theorem t88076_ok : checkTreeNode 12 85 11 [1,7,10,0,0,4,2,0,5,9,3] [] [] t88076 = true := by
  decide +kernel
def t88075 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t88075_ok : checkTreeNode 12 85 11 [1,7,0,0,0,4,2,0,5,9,3] [10] [] t88075 = true := by
  decide +kernel
def t88074 : CertTree := (.branch false t124982 [(3,t124983),(4,t124984),(7,t124985)])
theorem t88074_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,2,0,5,10,3] [] [] t88074 = true := by
  dsimp only [t88074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124982_ok,t124983_ok,t124984_ok,t124985_ok]
  decide +kernel
def t88073 : CertTree := (.conflictDup 0 3 6 9)
theorem t88073_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,2,10,5,0,3] [] [] t88073 = true := by
  decide +kernel
def t88072 : CertTree := (.conflictDup 1 3 4 7)
theorem t88072_ok : checkTreeNode 12 85 11 [1,7,9,0,10,4,2,0,5,0,3] [] [] t88072 = true := by
  decide +kernel
def t88071 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t88071_ok : checkTreeNode 12 85 11 [1,7,9,10,0,4,2,0,5,0,3] [] [] t88071 = true := by
  decide +kernel
def t88070 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t88070_ok : checkTreeNode 12 85 11 [1,7,9,0,0,4,2,0,5,0,3] [10] [] t88070 = true := by
  decide +kernel
def t88069 : CertTree := (.branch false t124978 [(1,t124979),(4,t124980),(7,t124981)])
theorem t88069_ok : checkTreeNode 12 85 11 [1,0,5,9,0,4,2,0,8,7,3] [] [] t88069 = true := by
  dsimp only [t88069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124978_ok,t124979_ok,t124980_ok,t124981_ok]
  decide +kernel
def t88068 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t88068_ok : checkTreeNode 12 85 11 [1,0,5,9,0,4,2,10,7,8,3] [] [] t88068 = true := by
  decide +kernel
def t88067 : CertTree := (.conflictDup 2 4 4 6)
theorem t88067_ok : checkTreeNode 12 85 11 [1,0,5,9,10,4,2,0,7,8,3] [] [] t88067 = true := by
  decide +kernel
def t88066 : CertTree := (.conflictDup 0 2 9 11)
theorem t88066_ok : checkTreeNode 12 85 11 [1,10,5,9,0,4,2,0,7,8,3] [] [] t88066 = true := by
  decide +kernel
def t88065 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t88065_ok : checkTreeNode 12 85 11 [1,0,5,9,0,4,2,0,7,8,3] [10] [] t88065 = true := by
  decide +kernel
def t52190 : CertTree := (.branch false t88102 [(1,t88103),(2,t88104),(4,t88105),(7,t88106)])
theorem t52190_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,2,0,9,5,3] [] [] t52190 = true := by
  dsimp only [t52190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88102_ok,t88103_ok,t88104_ok,t88105_ok,t88106_ok]
  decide +kernel
def t52189 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829089e3882),(625,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t52189_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,2,9,0,5,3] [] [] t52189 = true := by
  decide +kernel
def t52188 : CertTree := (.dual 33 [(1,p 0xbae5a0e2d0614828941079e3882),(2,p 0x2ea9283884185922082),(2,p 0x1744841c48a1082)] [])
theorem t52188_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,2,0,0,5,3] [] [] t52188 = true := by
  decide +kernel
def t52187 : CertTree := (.branch false t88097 [(1,t88098),(4,t88099),(7,t88100),(8,t88101)])
theorem t52187_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,2,0,0,5,3] [] [] t52187 = true := by
  dsimp only [t52187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88097_ok,t88098_ok,t88099_ok,t88100_ok,t88101_ok]
  decide +kernel
def t52186 : CertTree := (.advance 0 2 t88096)
theorem t52186_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,2,0,0,5,3] [] [] t52186 = true := by
  dsimp only [t52186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88096_ok]
  decide +kernel
def t52185 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t52185_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,2,0,0,5,3] [9] [] t52185 = true := by
  decide +kernel
def t52184 : CertTree := (.branch false t88091 [(1,t88092),(3,t88093),(4,t88094),(7,t88095)])
theorem t52184_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,2,0,9,5,3] [] [] t52184 = true := by
  dsimp only [t52184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88091_ok,t88092_ok,t88093_ok,t88094_ok,t88095_ok]
  decide +kernel
def t52183 : CertTree := (.dual 10002 [(244,p 0xb96940b49c5a4c4511c831a3082),(366,p 0xb96940b49c5a4c44f1c83122082),(1341,p 0x525234910830e1882)] [])
theorem t52183_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,2,9,0,5,3] [] [] t52183 = true := by
  decide +kernel
def t52182 : CertTree := (.dual 10002 [(217,p 0xbae5a0e2d061482911c831e3882),(218,p 0xbae5a0e2d061482911c831a3082),(435,p 0x5d1210710830b10830e1882),(434,p 0x5d1210710830910830e1882),(435,p 0xb90840910830e1882)] [])
theorem t52182_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,2,0,0,5,3] [] [] t52182 = true := by
  decide +kernel
def t52181 : CertTree := (.branch false t88086 [(1,t88087),(4,t88088),(7,t88089),(8,t88090)])
theorem t52181_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,2,0,0,5,3] [] [] t52181 = true := by
  dsimp only [t52181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88086_ok,t88087_ok,t88088_ok,t88089_ok,t88090_ok]
  decide +kernel
def t52180 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t52180_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,2,0,0,5,3] [] [] t52180 = true := by
  decide +kernel
def t52179 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t52179_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,2,0,0,5,3] [9] [] t52179 = true := by
  decide +kernel
def t52178 : CertTree := (.conflictDup 6 8 9 11)
theorem t52178_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,2,9,5,8,3] [] [] t52178 = true := by
  decide +kernel
def t52177 : CertTree := (.conflictDup 3 5 8 11)
theorem t52177_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,2,0,5,8,3] [] [] t52177 = true := by
  decide +kernel
def t52176 : CertTree := (.conflictDup 2 4 8 11)
theorem t52176_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,2,0,5,8,3] [] [] t52176 = true := by
  decide +kernel
def t52175 : CertTree := (.advance 0 2 t88085)
theorem t52175_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,2,0,5,8,3] [] [] t52175 = true := by
  dsimp only [t52175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88085_ok]
  decide +kernel
def t52174 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t52174_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,2,0,5,8,3] [9] [] t52174 = true := by
  decide +kernel
def t52173 : CertTree := (.conflictDup 6 8 9 11)
theorem t52173_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,2,9,5,8,3] [] [] t52173 = true := by
  decide +kernel
def t52172 : CertTree := (.conflictDup 4 6 8 10)
theorem t52172_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,2,0,5,8,3] [] [] t52172 = true := by
  decide +kernel
def t52171 : CertTree := (.conflictDup 2 4 8 11)
theorem t52171_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,2,0,5,8,3] [] [] t52171 = true := by
  decide +kernel
def t52170 : CertTree := (.conflictDup 1 3 8 11)
theorem t52170_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,2,0,5,8,3] [] [] t52170 = true := by
  decide +kernel
def t52169 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t52169_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,2,0,5,8,3] [9] [] t52169 = true := by
  decide +kernel
def t52168 : CertTree := (.branch false t88080 [(3,t88081),(4,t88082),(7,t88083),(9,t88084)])
theorem t52168_ok : checkTreeNode 12 85 10 [1,8,7,0,0,4,2,0,5,0,3] [] [] t52168 = true := by
  dsimp only [t52168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88080_ok,t88081_ok,t88082_ok,t88083_ok,t88084_ok]
  decide +kernel
def t52167 : CertTree := (.branch false t88075 [(2,t88076),(3,t88077),(4,t88078),(7,t88079)])
theorem t52167_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,2,0,5,9,3] [] [] t52167 = true := by
  dsimp only [t52167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88075_ok,t88076_ok,t88077_ok,t88078_ok,t88079_ok]
  decide +kernel
def t52166 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t52166_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,2,9,5,0,3] [] [] t52166 = true := by
  decide +kernel
def t52165 : CertTree := (.dual 10003 [(513,p 0x172d492e5a0e2d061282913c718838c2),(256,p 0xb96a493250710830b1c318818c2),(257,p 0x5cb524890838b1c318818c2),(256,p 0x5cb52489083891c318818c2)] [])
theorem t52165_ok : checkTreeNode 12 85 10 [1,7,0,0,9,4,2,0,5,0,3] [] [] t52165 = true := by
  decide +kernel
def t52164 : CertTree := (.dual 10002 [(278,p 0x172d492e5a0e2d062641483c718838c2),(833,p 0x172d492a4a0e25061e394824418820c2),(833,p 0xa52818c6)] [])
theorem t52164_ok : checkTreeNode 12 85 10 [1,7,0,9,0,4,2,0,5,0,3] [] [] t52164 = true := by
  decide +kernel
def t52163 : CertTree := (.branch false t88070 [(3,t88071),(4,t88072),(7,t88073),(9,t88074)])
theorem t52163_ok : checkTreeNode 12 85 10 [1,7,9,0,0,4,2,0,5,0,3] [] [] t52163 = true := by
  dsimp only [t52163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88070_ok,t88071_ok,t88072_ok,t88073_ok,t88074_ok]
  decide +kernel
def t52162 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t52162_ok : checkTreeNode 12 85 10 [1,7,0,0,0,4,2,0,5,0,3] [9] [] t52162 = true := by
  decide +kernel
def t52161 : CertTree := (.conflictDup 5 8 8 10)
theorem t52161_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,2,9,8,7,3] [] [] t52161 = true := by
  decide +kernel
def t52160 : CertTree := (.conflictDup 4 7 8 10)
theorem t52160_ok : checkTreeNode 12 85 10 [1,0,5,0,9,4,2,0,8,7,3] [] [] t52160 = true := by
  decide +kernel
def t52159 : CertTree := (.advance 9 11 t88069)
theorem t52159_ok : checkTreeNode 12 85 10 [1,0,5,9,0,4,2,0,8,7,3] [] [] t52159 = true := by
  dsimp only [t52159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88069_ok]
  decide +kernel
def t52158 : CertTree := (.conflictDup 0 2 9 11)
theorem t52158_ok : checkTreeNode 12 85 10 [1,9,5,0,0,4,2,0,8,7,3] [] [] t52158 = true := by
  decide +kernel
def t52157 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t52157_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,2,0,8,7,3] [9] [] t52157 = true := by
  decide +kernel
def t52156 : CertTree := (.dual 10001 [(645,p 0x2e5a0e2d062239481ca3162882),(323,p 0x264a0e21061e394814a3122082),(1451,p 0xa1082)] [])
theorem t52156_ok : checkTreeNode 12 85 10 [1,0,5,8,0,4,2,0,9,7,3] [] [] t52156 = true := by
  decide +kernel
def t52155 : CertTree := (.dual 10002 [(244,p 0x5cb4a05a4e2d262241481ca31a3082),(366,p 0x5cb4a05a4e2d262239481ca3122082),(1341,p 0x525218a50e1882)] [])
theorem t52155_ok : checkTreeNode 12 85 10 [1,0,5,8,0,4,2,9,0,7,3] [] [] t52155 = true := by
  decide +kernel
def t52154 : CertTree := (.conflictDup 2 4 4 6)
theorem t52154_ok : checkTreeNode 12 85 10 [1,0,5,8,9,4,2,0,0,7,3] [] [] t52154 = true := by
  decide +kernel
def t52153 : CertTree := (.conflictDup 0 2 9 11)
theorem t52153_ok : checkTreeNode 12 85 10 [1,9,5,8,0,4,2,0,0,7,3] [] [] t52153 = true := by
  decide +kernel
def t52152 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t52152_ok : checkTreeNode 12 85 10 [1,0,5,8,0,4,2,0,0,7,3] [9] [] t52152 = true := by
  decide +kernel
def t52151 : CertTree := (.conflictDup 6 8 9 11)
theorem t52151_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,2,9,7,8,3] [] [] t52151 = true := by
  decide +kernel
def t52150 : CertTree := (.conflictDup 4 7 8 10)
theorem t52150_ok : checkTreeNode 12 85 10 [1,0,5,0,9,4,2,0,7,8,3] [] [] t52150 = true := by
  decide +kernel
def t52149 : CertTree := (.branch false t88065 [(1,t88066),(4,t88067),(7,t88068)])
theorem t52149_ok : checkTreeNode 12 85 10 [1,0,5,9,0,4,2,0,7,8,3] [] [] t52149 = true := by
  dsimp only [t52149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88065_ok,t88066_ok,t88067_ok,t88068_ok]
  decide +kernel
def t52148 : CertTree := (.conflictDup 0 3 8 10)
theorem t52148_ok : checkTreeNode 12 85 10 [1,9,5,0,0,4,2,0,7,8,3] [] [] t52148 = true := by
  decide +kernel
def t52147 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t52147_ok : checkTreeNode 12 85 10 [1,0,5,0,0,4,2,0,7,8,3] [9] [] t52147 = true := by
  decide +kernel
def t27481 : CertTree := (.branch false t52185 [(1,t52186),(2,t52187),(4,t52188),(7,t52189),(8,t52190)])
theorem t27481_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,2,0,0,5,3] [] [] t27481 = true := by
  dsimp only [t27481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52185_ok,t52186_ok,t52187_ok,t52188_ok,t52189_ok,t52190_ok]
  decide +kernel
def t27480 : CertTree := (.branch false t52179 [(1,t52180),(3,t52181),(4,t52182),(7,t52183),(8,t52184)])
theorem t27480_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,2,0,0,5,3] [] [] t27480 = true := by
  dsimp only [t27480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52179_ok,t52180_ok,t52181_ok,t52182_ok,t52183_ok,t52184_ok]
  decide +kernel
def t27479 : CertTree := (.branch false t52174 [(1,t52175),(2,t52176),(4,t52177),(7,t52178)])
theorem t27479_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,2,0,5,8,3] [] [] t27479 = true := by
  dsimp only [t27479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52174_ok,t52175_ok,t52176_ok,t52177_ok,t52178_ok]
  decide +kernel
def t27478 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t27478_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,2,8,5,0,3] [] [] t27478 = true := by
  decide +kernel
def t27477 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t27477_ok : checkTreeNode 12 85 9 [1,0,0,7,8,4,2,0,5,0,3] [] [] t27477 = true := by
  decide +kernel
def t27476 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e394814a3122082),(714,p 0x294a0a1082)] [])
theorem t27476_ok : checkTreeNode 12 85 9 [1,0,8,7,0,4,2,0,5,0,3] [] [] t27476 = true := by
  decide +kernel
def t27475 : CertTree := (.dual 10003 [(556,p 0x172d492a520e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t27475_ok : checkTreeNode 12 85 9 [1,8,0,7,0,4,2,0,5,0,3] [] [] t27475 = true := by
  decide +kernel
def t27474 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t27474_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,2,0,5,0,3] [8] [] t27474 = true := by
  decide +kernel
def t27473 : CertTree := (.branch false t52169 [(1,t52170),(3,t52171),(4,t52172),(7,t52173)])
theorem t27473_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,2,0,5,8,3] [] [] t27473 = true := by
  dsimp only [t27473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52169_ok,t52170_ok,t52171_ok,t52172_ok,t52173_ok]
  decide +kernel
def t27472 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t27472_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,2,8,5,0,3] [] [] t27472 = true := by
  decide +kernel
def t27471 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t27471_ok : checkTreeNode 12 85 9 [1,0,7,0,8,4,2,0,5,0,3] [] [] t27471 = true := by
  decide +kernel
def t27470 : CertTree := (.dual 10003 [(1429,p 0x172d492a4a0e25061e394814a3122082),(714,p 0x294a0a1082)] [])
theorem t27470_ok : checkTreeNode 12 85 9 [1,0,7,8,0,4,2,0,5,0,3] [] [] t27470 = true := by
  decide +kernel
def t27469 : CertTree := (.advance 0 2 t52168)
theorem t27469_ok : checkTreeNode 12 85 9 [1,8,7,0,0,4,2,0,5,0,3] [] [] t27469 = true := by
  dsimp only [t27469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52168_ok]
  decide +kernel
def t27468 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t27468_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,2,0,5,0,3] [8] [] t27468 = true := by
  decide +kernel
def t27467 : CertTree := (.branch false t52162 [(2,t52163),(3,t52164),(4,t52165),(7,t52166),(9,t52167)])
theorem t27467_ok : checkTreeNode 12 85 9 [1,7,0,0,0,4,2,0,5,0,3] [] [] t27467 = true := by
  dsimp only [t27467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52162_ok,t52163_ok,t52164_ok,t52165_ok,t52166_ok,t52167_ok]
  decide +kernel
def t27466 : CertTree := (.branch false t52157 [(1,t52158),(3,t52159),(4,t52160),(7,t52161)])
theorem t27466_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,2,0,8,7,3] [] [] t27466 = true := by
  dsimp only [t27466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52157_ok,t52158_ok,t52159_ok,t52160_ok,t52161_ok]
  decide +kernel
def t27465 : CertTree := (.conflictDup 6 8 9 11)
theorem t27465_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,2,8,0,7,3] [] [] t27465 = true := by
  decide +kernel
def t27464 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t27464_ok : checkTreeNode 12 85 9 [1,0,5,0,8,4,2,0,0,7,3] [] [] t27464 = true := by
  decide +kernel
def t27463 : CertTree := (.branch false t52152 [(1,t52153),(4,t52154),(7,t52155),(8,t52156)])
theorem t27463_ok : checkTreeNode 12 85 9 [1,0,5,8,0,4,2,0,0,7,3] [] [] t27463 = true := by
  dsimp only [t27463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52152_ok,t52153_ok,t52154_ok,t52155_ok,t52156_ok]
  decide +kernel
def t27462 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t27462_ok : checkTreeNode 12 85 9 [1,8,5,0,0,4,2,0,0,7,3] [] [] t27462 = true := by
  decide +kernel
def t27461 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t27461_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,2,0,0,7,3] [8] [] t27461 = true := by
  decide +kernel
def t27460 : CertTree := (.branch false t52147 [(1,t52148),(3,t52149),(4,t52150),(7,t52151)])
theorem t27460_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,2,0,7,8,3] [] [] t27460 = true := by
  dsimp only [t27460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52147_ok,t52148_ok,t52149_ok,t52150_ok,t52151_ok]
  decide +kernel
def t27459 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t27459_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,2,8,7,0,3] [] [] t27459 = true := by
  decide +kernel
def t27458 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t27458_ok : checkTreeNode 12 85 9 [1,0,5,0,8,4,2,0,7,0,3] [] [] t27458 = true := by
  decide +kernel
def t27457 : CertTree := (.dual 20 [(1,p 0x172d492a4a0e25061e394818a3122082),(1,p 0x172d492a4a0e25061e314814a3122082),(1,p 0x172d49264a0e25061e314814a3122082),(1,p 0x2d4a0a1082)] [])
theorem t27457_ok : checkTreeNode 12 85 9 [1,0,5,8,0,4,2,0,7,0,3] [] [] t27457 = true := by
  decide +kernel
def t27456 : CertTree := (.dual 10000 [(357,p 0x172d492e5a0e2d062678e41872083902),(714,p 0x172d49264a0e21061e58841842082102),(358,p 0x5cb52499083884187922106),(2142,p 0x5294)] [])
theorem t27456_ok : checkTreeNode 12 85 9 [1,8,5,0,0,4,2,0,7,0,3] [] [] t27456 = true := by
  decide +kernel
def t27455 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t27455_ok : checkTreeNode 12 85 9 [1,0,5,0,0,4,2,0,7,0,3] [8] [] t27455 = true := by
  decide +kernel
def t13811 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(238,p 0x890838841879248e1882),(2143,p 0x59238a1082),(238,p 0x1238a1082)] [])
theorem t13811_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,2,0,7,5,3] [] [] t13811 = true := by
  decide +kernel
def t13810 : CertTree := (.dual 10000 [(625,p 0x172d2816938b4988a27922082),(833,p 0xb4a469638e1882),(625,p 0x59238a1082),(209,p 0x1238a1082),(625,p 0x10840a1082)] [])
theorem t13810_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,2,7,0,5,3] [] [] t13810 = true := by
  decide +kernel
def t13809 : CertTree := (.dual 10006 [(385,p 0x175cb41c5a0c2d052a79e3882),(1153,p 0x5d121071638e1882),(385,p 0x421010840a1082)] [])
theorem t13809_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,2,0,0,5,3] [] [] t13809 = true := by
  decide +kernel
def t13808 : CertTree := (.advance 9 11 t27481)
theorem t13808_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,2,0,0,5,3] [] [] t13808 = true := by
  dsimp only [t13808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27481_ok]
  decide +kernel
def t13807 : CertTree := (.advance 9 11 t27480)
theorem t13807_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,2,0,0,5,3] [] [] t13807 = true := by
  dsimp only [t13807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27480_ok]
  decide +kernel
def t13806 : CertTree := (.conflictDup 0 2 9 11)
theorem t13806_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,2,0,0,5,3] [] [] t13806 = true := by
  decide +kernel
def t13805 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t13805_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,2,0,0,5,3] [7] [] t13805 = true := by
  decide +kernel
def t13804 : CertTree := (.dual 9998 [(714,p 0xb96838b41889e7922082),(238,p 0x890838841879248e1882),(2143,p 0x59238a1082),(238,p 0x1238a1082)] [])
theorem t13804_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,2,0,5,7,3] [] [] t13804 = true := by
  decide +kernel
def t13803 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t13803_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,2,7,5,0,3] [] [] t13803 = true := by
  decide +kernel
def t13802 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0xb96a49121071638e1882)] [])
theorem t13802_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,2,0,5,0,3] [] [] t13802 = true := by
  decide +kernel
def t13801 : CertTree := (.branch false t27474 [(1,t27475),(2,t27476),(4,t27477),(7,t27478),(9,t27479)])
theorem t13801_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,2,0,5,0,3] [] [] t13801 = true := by
  dsimp only [t13801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27474_ok,t27475_ok,t27476_ok,t27477_ok,t27478_ok,t27479_ok]
  decide +kernel
def t13800 : CertTree := (.branch false t27468 [(1,t27469),(3,t27470),(4,t27471),(7,t27472),(9,t27473)])
theorem t13800_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,2,0,5,0,3] [] [] t13800 = true := by
  dsimp only [t13800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27468_ok,t27469_ok,t27470_ok,t27471_ok,t27472_ok,t27473_ok]
  decide +kernel
def t13799 : CertTree := (.advance 0 2 t27467)
theorem t13799_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,2,0,5,0,3] [] [] t13799 = true := by
  dsimp only [t13799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27467_ok]
  decide +kernel
def t13798 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13798_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,2,0,5,0,3] [7] [] t13798 = true := by
  decide +kernel
def t13797 : CertTree := (.branch false t27461 [(1,t27462),(3,t27463),(4,t27464),(7,t27465),(8,t27466)])
theorem t13797_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,2,0,0,7,3] [] [] t13797 = true := by
  dsimp only [t13797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27461_ok,t27462_ok,t27463_ok,t27464_ok,t27465_ok,t27466_ok]
  decide +kernel
def t13796 : CertTree := (.branch false t27455 [(1,t27456),(3,t27457),(4,t27458),(7,t27459),(9,t27460)])
theorem t13796_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,2,0,7,0,3] [] [] t13796 = true := by
  dsimp only [t13796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27455_ok,t27456_ok,t27457_ok,t27458_ok,t27459_ok,t27460_ok]
  decide +kernel
def t13795 : CertTree := (.dual 10005 [(278,p 0x2eb96940b49c5a4c4d120831e3882),(278,p 0x2eb96940b49c524c44f1883122082),(425,p 0x2eb94940949c4a4c3c910830e1882),(352,p 0x2e4a522c910830e1882),(593,p 0x16a50b10840a1082),(352,p 0x5a9410840a1082)] [])
theorem t13795_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,2,7,0,0,3] [] [] t13795 = true := by
  decide +kernel
def t13794 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0614829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t13794_ok : checkTreeNode 12 85 8 [1,0,5,0,7,4,2,0,0,0,3] [] [] t13794 = true := by
  decide +kernel
def t13793 : CertTree := (.dual 10002 [(317,p 0x2ebae5a0e2d062239481ca3122082),(477,p 0x2eba64a0e21061e394814a3122082),(873,p 0x175d3210710830f14a4122082),(317,p 0x2a4a52)] [])
theorem t13793_ok : checkTreeNode 12 85 8 [1,0,5,7,0,4,2,0,0,0,3] [] [] t13793 = true := by
  decide +kernel
def t13792 : CertTree := (.dual 10006 [(27,p 0x2ebae5a0e25062278e41872083902),(1462,p 0x2eba64a0e21061e58841842082102),(240,p 0x175d121071e58841842082102),(851,p 0x1755121071e2108),(213,p 0x5a942108162108)] [])
theorem t13792_ok : checkTreeNode 12 85 8 [1,7,5,0,0,4,2,0,0,0,3] [] [] t13792 = true := by
  decide +kernel
def t13791 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13791_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,2,0,0,0,3] [7] [] t13791 = true := by
  decide +kernel
def t6234 : CertTree := (.branch false t13805 [(1,t13806),(2,t13807),(3,t13808),(4,t13809),(7,t13810),(8,t13811)])
theorem t6234_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,2,0,0,5,3] [] [] t6234 = true := by
  dsimp only [t6234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13805_ok,t13806_ok,t13807_ok,t13808_ok,t13809_ok,t13810_ok,t13811_ok]
  decide +kernel
def t6233 : CertTree := (.branch false t13798 [(1,t13799),(2,t13800),(3,t13801),(4,t13802),(7,t13803),(9,t13804)])
theorem t6233_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,2,0,5,0,3] [] [] t6233 = true := by
  dsimp only [t6233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13798_ok,t13799_ok,t13800_ok,t13801_ok,t13802_ok,t13803_ok,t13804_ok]
  decide +kernel
def t6232 : CertTree := (.branch false t13791 [(1,t13792),(3,t13793),(4,t13794),(7,t13795),(8,t13796),(9,t13797)])
theorem t6232_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,2,0,0,0,3] [] [] t6232 = true := by
  dsimp only [t6232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13791_ok,t13792_ok,t13793_ok,t13794_ok,t13795_ok,t13796_ok,t13797_ok]
  decide +kernel
def t2316 : CertTree := (.advance 5 7 t6234)
theorem t2316_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,2,0,0,5,3] [] [] t2316 = true := by
  dsimp only [t2316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6234_ok]
  decide +kernel
def t2315 : CertTree := (.advance 5 7 t6233)
theorem t2315_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,2,0,5,0,3] [] [] t2315 = true := by
  dsimp only [t2315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6233_ok]
  decide +kernel
def t2314 : CertTree := (.dual 10002 [(174,p 0x5d72d2816938b4989a289e3882),(283,p 0x5d72d2816938b49889e6922082),(608,p 0x5d729281293894988964922082),(87,p 0x5c94a459248e1882),(1022,p 0x16a50b10840a1082),(87,p 0x5a9410840a1082)] [])
theorem t2314_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,2,5,0,0,3] [] [] t2314 = true := by
  decide +kernel
def t2313 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2313_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,2,0,0,0,3] [] [] t2313 = true := by
  decide +kernel
def t2312 : CertTree := (.dual 10000 [(526,p 0x5d75cb41c5a0c4482907962882),(527,p 0x5d74c941c420c3c72904922082),(1052,p 0x5c94a438a1082),(263,p 0x2d4a0a1082)] [])
theorem t2312_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,2,0,0,0,3] [] [] t2312 = true := by
  decide +kernel
def t2311 : CertTree := (.advance 5 7 t6232)
theorem t2311_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,2,0,0,0,3] [] [] t2311 = true := by
  dsimp only [t2311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6232_ok]
  decide +kernel
def t2310 : CertTree := (.conflictDup 0 2 5 7)
theorem t2310_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,2,0,0,0,3] [] [] t2310 = true := by
  decide +kernel
def t2309 : CertTree := (.dual 48 [(2,p 0xbaeb96838941889e6962882),(1,p 0xbaeb92838841879a5922082),(2,p 0xbaeb90838841879a4922082),(3,p 0x5d744841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t2309_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,2,0,0,0,3] [5] [] t2309 = true := by
  decide +kernel
def t707 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d320c51a5922082),(1072,p 0x175cb5245a904d11cc51a5922082),(357,p 0xb94a50d18c50a1082),(357,p 0x17294a0a1082)] [])
theorem t707_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,2,4,0,0] [] [] t707 = true := by
  decide +kernel
def t706 : CertTree := (.dual 10002 [(881,p 0x175d72d2816939320c51e6962882),(103,p 0x175d72d2816939120c51648e1882),(95,p 0xbae4a5244831438e1882),(165,p 0x175c94a438e1882)] [])
theorem t706_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,4,2,0,0,0] [] [] t706 = true := by
  decide +kernel
def t705 : CertTree := (.dual 10001 [(326,p 0x175d72d282e51cc24e52269a3082),(217,p 0x175d72d282641cc20e51a6962882),(653,p 0x175d72d282241cc20e51a58e1882),(326,p 0x5d74c94a038a1082),(326,p 0x5cb52838a1082),(543,p 0x17294a0a1082)] [])
theorem t705_ok : checkTreeNode 12 85 5 [1,0,0,0,3,4,0,2,0,0,0] [] [] t705 = true := by
  decide +kernel
def t704 : CertTree := (.dual 25 [(1,p 0x175d72d282ea90628831069a2882),(2,p 0x175d72d282688e62863105922082),(2,p 0x17294a0a1082)] [])
theorem t704_ok : checkTreeNode 12 85 5 [1,0,0,4,3,0,0,2,0,0,0] [] [] t704 = true := by
  decide +kernel
def t703 : CertTree := (.dual 20 [(2,p 0x175d72d282e990628d1883162882),(1,p 0xb96a50d18c50e1882),(2,p 0x2e5294)] [])
theorem t703_ok : checkTreeNode 12 85 5 [1,0,4,0,3,0,0,2,0,0,0] [] [] t703 = true := by
  decide +kernel
def t702 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t702_ok : checkTreeNode 12 85 5 [1,4,0,0,3,0,0,2,0,0,0] [] [] t702 = true := by
  decide +kernel
def t701 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d320c51e6962882),(1,p 0x2ebae5a504d11cc51a5922082),(2,p 0x2ebae5a504511cc51a4922082),(3,p 0xbae5a5244f18c51638e1882),(1,p 0x172d4a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t701_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,2,0,0,0] [4] [] t701 = true := by
  decide +kernel
def t679 : CertTree := (.dual 9999 [(764,p 0xbae5a502d272689e5962882),(262,p 0xbae5a502d27228965922082),(197,p 0x2d4a2259238e1882),(480,p 0x2d4a1e59238a1082),(109,p 0xb52859238a1082),(109,p 0xb52838a1082)] [])
theorem t679_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,4,0,0,3] [] [] t679 = true := by
  decide +kernel
def t678 : CertTree := (.branch false t2309 [(1,t2310),(2,t2311),(3,t2312),(4,t2313),(7,t2314),(8,t2315),(9,t2316)])
theorem t678_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,2,0,0,0,3] [] [] t678 = true := by
  dsimp only [t678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2309_ok,t2310_ok,t2311_ok,t2312_ok,t2313_ok,t2314_ok,t2315_ok,t2316_ok]
  decide +kernel
end Pure12L85
