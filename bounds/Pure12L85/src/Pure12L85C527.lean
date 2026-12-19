import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210964 : CertTree := (.conflictDup 3 7 7 11)
theorem t210964_ok : checkTreeNode 12 85 18 [1,4,15,7,6,10,8,17,2,9,3] [] [] t210964 = true := by
  decide +kernel
def t210963 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210963_ok : checkTreeNode 12 85 18 [1,4,15,7,6,10,8,0,2,9,3] [17] [] t210963 = true := by
  decide +kernel
def t210332 : CertTree := (.branch false t210963 [(7,t210964)])
theorem t210332_ok : checkTreeNode 12 85 17 [1,4,15,7,6,10,8,0,2,9,3] [] [] t210332 = true := by
  dsimp only [t210332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210963_ok,t210964_ok]
  decide +kernel
def t208674 : CertTree := (.conflictDup 2 4 7 11)
theorem t208674_ok : checkTreeNode 12 85 16 [1,4,15,11,6,13,8,14,2,7,3] [] [] t208674 = true := by
  decide +kernel
def t208673 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208673_ok : checkTreeNode 12 85 16 [1,4,0,11,6,13,8,14,2,7,3] [15] [] t208673 = true := by
  decide +kernel
def t208672 : CertTree := (.conflictDup 3 6 6 8)
theorem t208672_ok : checkTreeNode 12 85 16 [1,4,0,7,6,10,8,15,2,9,3] [] [] t208672 = true := by
  decide +kernel
def t208671 : CertTree := (.advance 4 6 t210332)
theorem t208671_ok : checkTreeNode 12 85 16 [1,4,15,7,6,10,8,0,2,9,3] [] [] t208671 = true := by
  dsimp only [t208671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210332_ok]
  decide +kernel
def t208670 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208670_ok : checkTreeNode 12 85 16 [1,4,0,7,6,10,8,0,2,9,3] [15] [] t208670 = true := by
  decide +kernel
def t203020 : CertTree := (.branch false t208673 [(2,t208674)])
theorem t203020_ok : checkTreeNode 12 85 15 [1,4,0,11,6,13,8,14,2,7,3] [] [] t203020 = true := by
  dsimp only [t203020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208673_ok,t208674_ok]
  decide +kernel
def t203019 : CertTree := (.conflictDup 0 3 4 6)
theorem t203019_ok : checkTreeNode 12 85 15 [1,4,14,11,6,13,8,0,2,7,3] [] [] t203019 = true := by
  decide +kernel
def t203018 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203018_ok : checkTreeNode 12 85 15 [1,4,0,11,6,13,8,0,2,7,3] [14] [] t203018 = true := by
  decide +kernel
def t203017 : CertTree := (.conflictDup 3 6 7 11)
theorem t203017_ok : checkTreeNode 12 85 15 [1,4,0,12,6,9,7,14,2,8,3] [] [] t203017 = true := by
  decide +kernel
def t203016 : CertTree := (.conflictDup 1 3 3 5)
theorem t203016_ok : checkTreeNode 12 85 15 [1,4,14,12,6,9,7,0,2,8,3] [] [] t203016 = true := by
  decide +kernel
def t203015 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203015_ok : checkTreeNode 12 85 15 [1,4,0,12,6,9,7,0,2,8,3] [14] [] t203015 = true := by
  decide +kernel
def t203014 : CertTree := (.conflictDup 3 6 7 11)
theorem t203014_ok : checkTreeNode 12 85 15 [1,4,0,9,6,12,7,14,2,8,3] [] [] t203014 = true := by
  decide +kernel
def t203013 : CertTree := (.conflictDup 0 3 5 7)
theorem t203013_ok : checkTreeNode 12 85 15 [1,4,14,9,6,12,7,0,2,8,3] [] [] t203013 = true := by
  decide +kernel
def t203012 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203012_ok : checkTreeNode 12 85 15 [1,4,0,9,6,12,7,0,2,8,3] [14] [] t203012 = true := by
  decide +kernel
def t203011 : CertTree := (.conflictDup 2 5 7 11)
theorem t203011_ok : checkTreeNode 12 85 15 [1,4,12,9,6,0,7,14,2,8,3] [] [] t203011 = true := by
  decide +kernel
def t203010 : CertTree := (.conflictDup 2 4 5 7)
theorem t203010_ok : checkTreeNode 12 85 15 [1,4,12,9,6,14,7,0,2,8,3] [] [] t203010 = true := by
  decide +kernel
def t203009 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203009_ok : checkTreeNode 12 85 15 [1,4,12,9,6,0,7,0,2,8,3] [14] [] t203009 = true := by
  decide +kernel
def t203008 : CertTree := (.branch false t208670 [(2,t208671),(7,t208672)])
theorem t203008_ok : checkTreeNode 12 85 15 [1,4,0,7,6,10,8,0,2,9,3] [] [] t203008 = true := by
  dsimp only [t203008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208670_ok,t208671_ok,t208672_ok]
  decide +kernel
def t190017 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t190017_ok : checkTreeNode 12 85 14 [1,4,0,11,6,0,8,13,2,7,3] [] [] t190017 = true := by
  decide +kernel
def t190016 : CertTree := (.branch false t203018 [(2,t203019),(7,t203020)])
theorem t190016_ok : checkTreeNode 12 85 14 [1,4,0,11,6,13,8,0,2,7,3] [] [] t190016 = true := by
  dsimp only [t190016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203018_ok,t203019_ok,t203020_ok]
  decide +kernel
def t190015 : CertTree := (.conflictDup 1 3 3 5)
theorem t190015_ok : checkTreeNode 12 85 14 [1,4,13,11,6,0,8,0,2,7,3] [] [] t190015 = true := by
  decide +kernel
def t190014 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t190014_ok : checkTreeNode 12 85 14 [1,4,0,11,6,0,8,0,2,7,3] [13] [] t190014 = true := by
  decide +kernel
def t190013 : CertTree := (.branch false t203015 [(2,t203016),(7,t203017)])
theorem t190013_ok : checkTreeNode 12 85 14 [1,4,0,12,6,9,7,0,2,8,3] [] [] t190013 = true := by
  dsimp only [t190013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203015_ok,t203016_ok,t203017_ok]
  decide +kernel
def t190012 : CertTree := (.branch false t203012 [(2,t203013),(7,t203014)])
theorem t190012_ok : checkTreeNode 12 85 14 [1,4,0,9,6,12,7,0,2,8,3] [] [] t190012 = true := by
  dsimp only [t190012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203012_ok,t203013_ok,t203014_ok]
  decide +kernel
def t190011 : CertTree := (.branch false t203009 [(5,t203010),(7,t203011)])
theorem t190011_ok : checkTreeNode 12 85 14 [1,4,12,9,6,0,7,0,2,8,3] [] [] t190011 = true := by
  dsimp only [t190011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203009_ok,t203010_ok,t203011_ok]
  decide +kernel
def t190010 : CertTree := (.advance 8 11 t203008)
theorem t190010_ok : checkTreeNode 12 85 14 [1,4,0,7,6,10,8,0,2,9,3] [] [] t190010 = true := by
  dsimp only [t190010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203008_ok]
  decide +kernel
def t164027 : CertTree := (.branch false t190014 [(2,t190015),(5,t190016),(7,t190017)])
theorem t164027_ok : checkTreeNode 12 85 13 [1,4,0,11,6,0,8,0,2,7,3] [] [] t164027 = true := by
  dsimp only [t164027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190014_ok,t190015_ok,t190016_ok,t190017_ok]
  decide +kernel
def t164026 : CertTree := (.conflictDup 4 7 7 10)
theorem t164026_ok : checkTreeNode 12 85 13 [1,4,0,0,6,9,7,12,2,8,3] [] [] t164026 = true := by
  decide +kernel
def t164025 : CertTree := (.advance 8 11 t190013)
theorem t164025_ok : checkTreeNode 12 85 13 [1,4,0,12,6,9,7,0,2,8,3] [] [] t164025 = true := by
  dsimp only [t164025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190013_ok]
  decide +kernel
def t164024 : CertTree := (.conflictDup 1 3 5 7)
theorem t164024_ok : checkTreeNode 12 85 13 [1,4,12,0,6,9,7,0,2,8,3] [] [] t164024 = true := by
  decide +kernel
def t164023 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t164023_ok : checkTreeNode 12 85 13 [1,4,0,0,6,9,7,0,2,8,3] [12] [] t164023 = true := by
  decide +kernel
def t164022 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t164022_ok : checkTreeNode 12 85 13 [1,4,0,9,6,0,7,12,2,8,3] [] [] t164022 = true := by
  decide +kernel
def t164021 : CertTree := (.advance 8 11 t190012)
theorem t164021_ok : checkTreeNode 12 85 13 [1,4,0,9,6,12,7,0,2,8,3] [] [] t164021 = true := by
  dsimp only [t164021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190012_ok]
  decide +kernel
def t164020 : CertTree := (.advance 8 11 t190011)
theorem t164020_ok : checkTreeNode 12 85 13 [1,4,12,9,6,0,7,0,2,8,3] [] [] t164020 = true := by
  dsimp only [t164020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190011_ok]
  decide +kernel
def t164019 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164019_ok : checkTreeNode 12 85 13 [1,4,0,9,6,0,7,0,2,8,3] [12] [] t164019 = true := by
  decide +kernel
def t164018 : CertTree := (.advance 3 5 t190010)
theorem t164018_ok : checkTreeNode 12 85 13 [1,4,0,7,6,10,8,0,2,9,3] [] [] t164018 = true := by
  dsimp only [t164018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190010_ok]
  decide +kernel
def t126577 : CertTree := (.dual 10 [(1,p 0x88e628d2c418820c2),(1,p 0x78e628b1c318818c2)] [])
theorem t126577_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,8,11,2,7,3] [] [] t126577 = true := by
  decide +kernel
def t126576 : CertTree := (.dual 10000 [(3333,p 0x12840b1c318818c2),(3334,p 0x84202108)] [])
theorem t126576_ok : checkTreeNode 12 85 12 [1,4,0,0,6,11,8,0,2,7,3] [] [] t126576 = true := by
  decide +kernel
def t126575 : CertTree := (.advance 8 11 t164027)
theorem t126575_ok : checkTreeNode 12 85 12 [1,4,0,11,6,0,8,0,2,7,3] [] [] t126575 = true := by
  dsimp only [t126575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164027_ok]
  decide +kernel
def t126574 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t126574_ok : checkTreeNode 12 85 12 [1,4,11,0,6,0,8,0,2,7,3] [] [] t126574 = true := by
  decide +kernel
def t126573 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t126573_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,8,0,2,7,3] [11] [] t126573 = true := by
  decide +kernel
def t126572 : CertTree := (.conflictDup 4 6 9 11)
theorem t126572_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,0,7,2,11,3] [] [] t126572 = true := by
  decide +kernel
def t126571 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t126571_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,11,7,2,0,3] [] [] t126571 = true := by
  decide +kernel
def t126570 : CertTree := (.conflictDup 0 3 3 5)
theorem t126570_ok : checkTreeNode 12 85 12 [1,4,11,10,6,8,0,7,2,0,3] [] [] t126570 = true := by
  decide +kernel
def t126569 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126569_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,0,7,2,0,3] [11] [] t126569 = true := by
  decide +kernel
def t126568 : CertTree := (.conflictDup 3 5 9 11)
theorem t126568_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,0,7,2,11,3] [] [] t126568 = true := by
  decide +kernel
def t126567 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t126567_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,11,7,2,0,3] [] [] t126567 = true := by
  decide +kernel
def t126566 : CertTree := (.conflictDup 0 3 4 6)
theorem t126566_ok : checkTreeNode 12 85 12 [1,4,11,8,6,10,0,7,2,0,3] [] [] t126566 = true := by
  decide +kernel
def t126565 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126565_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,0,7,2,0,3] [11] [] t126565 = true := by
  decide +kernel
def t126564 : CertTree := (.branch false t164023 [(2,t164024),(3,t164025),(7,t164026)])
theorem t126564_ok : checkTreeNode 12 85 12 [1,4,0,0,6,9,7,0,2,8,3] [] [] t126564 = true := by
  dsimp only [t126564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164023_ok,t164024_ok,t164025_ok,t164026_ok]
  decide +kernel
def t126563 : CertTree := (.branch false t164019 [(2,t164020),(5,t164021),(7,t164022)])
theorem t126563_ok : checkTreeNode 12 85 12 [1,4,0,9,6,0,7,0,2,8,3] [] [] t126563 = true := by
  dsimp only [t126563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164019_ok,t164020_ok,t164021_ok,t164022_ok]
  decide +kernel
def t126562 : CertTree := (.conflictDup 4 6 8 10)
theorem t126562_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,8,2,11,3] [] [] t126562 = true := by
  decide +kernel
def t126561 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t126561_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,11,8,2,0,3] [] [] t126561 = true := by
  decide +kernel
def t126560 : CertTree := (.conflictDup 1 3 3 5)
theorem t126560_ok : checkTreeNode 12 85 12 [1,4,11,9,6,7,0,8,2,0,3] [] [] t126560 = true := by
  decide +kernel
def t126559 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126559_ok : checkTreeNode 12 85 12 [1,4,0,9,6,7,0,8,2,0,3] [11] [] t126559 = true := by
  decide +kernel
def t126558 : CertTree := (.conflictDup 3 5 8 10)
theorem t126558_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,8,2,11,3] [] [] t126558 = true := by
  decide +kernel
def t126557 : CertTree := (.dual 10000 [(833,p 0xb96a48b520528e2c518828c2),(417,p 0xb96a48b520528e24418820c2),(1250,p 0x5294)] [])
theorem t126557_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,11,8,2,0,3] [] [] t126557 = true := by
  decide +kernel
def t126556 : CertTree := (.conflictDup 1 3 4 6)
theorem t126556_ok : checkTreeNode 12 85 12 [1,4,11,7,6,9,0,8,2,0,3] [] [] t126556 = true := by
  decide +kernel
def t126555 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126555_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,0,8,2,0,3] [11] [] t126555 = true := by
  decide +kernel
def t126554 : CertTree := (.advance 9 11 t164018)
theorem t126554_ok : checkTreeNode 12 85 12 [1,4,0,7,6,10,8,0,2,9,3] [] [] t126554 = true := by
  dsimp only [t126554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164018_ok]
  decide +kernel
def t89620 : CertTree := (.branch false t126573 [(2,t126574),(3,t126575),(5,t126576),(7,t126577)])
theorem t89620_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,8,0,2,7,3] [] [] t89620 = true := by
  dsimp only [t89620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126573_ok,t126574_ok,t126575_ok,t126576_ok,t126577_ok]
  decide +kernel
def t89619 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t89619_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,0,7,2,10,3] [] [] t89619 = true := by
  decide +kernel
def t89618 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t89618_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,10,7,2,0,3] [] [] t89618 = true := by
  decide +kernel
def t89617 : CertTree := (.branch false t126569 [(2,t126570),(6,t126571),(9,t126572)])
theorem t89617_ok : checkTreeNode 12 85 11 [1,4,0,10,6,8,0,7,2,0,3] [] [] t89617 = true := by
  dsimp only [t89617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126569_ok,t126570_ok,t126571_ok,t126572_ok]
  decide +kernel
def t89616 : CertTree := (.conflictDup 1 3 4 6)
theorem t89616_ok : checkTreeNode 12 85 11 [1,4,10,0,6,8,0,7,2,0,3] [] [] t89616 = true := by
  decide +kernel
def t89615 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t89615_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,0,7,2,0,3] [10] [] t89615 = true := by
  decide +kernel
def t89614 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t89614_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,7,2,10,3] [] [] t89614 = true := by
  decide +kernel
def t89613 : CertTree := (.dual 20 [(1,p 0xb96a48b5205a8e4c931439882c518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(1,p 0x5cb5245a903c6314318824318818c2)] [])
theorem t89613_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,10,7,2,0,3] [] [] t89613 = true := by
  decide +kernel
def t89612 : CertTree := (.branch false t126565 [(2,t126566),(6,t126567),(9,t126568)])
theorem t89612_ok : checkTreeNode 12 85 11 [1,4,0,8,6,10,0,7,2,0,3] [] [] t89612 = true := by
  dsimp only [t89612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126565_ok,t126566_ok,t126567_ok,t126568_ok]
  decide +kernel
def t89611 : CertTree := (.conflictDup 1 3 3 5)
theorem t89611_ok : checkTreeNode 12 85 11 [1,4,10,8,6,0,0,7,2,0,3] [] [] t89611 = true := by
  decide +kernel
def t89610 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t89610_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,0,7,2,0,3] [10] [] t89610 = true := by
  decide +kernel
def t89609 : CertTree := (.advance 9 11 t126564)
theorem t89609_ok : checkTreeNode 12 85 11 [1,4,0,0,6,9,7,0,2,8,3] [] [] t89609 = true := by
  dsimp only [t89609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126564_ok]
  decide +kernel
def t89608 : CertTree := (.advance 9 11 t126563)
theorem t89608_ok : checkTreeNode 12 85 11 [1,4,0,9,6,0,7,0,2,8,3] [] [] t89608 = true := by
  dsimp only [t89608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126563_ok]
  decide +kernel
def t89607 : CertTree := (.conflictDup 4 6 8 11)
theorem t89607_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,7,0,2,10,3] [] [] t89607 = true := by
  decide +kernel
def t89606 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89606_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,7,10,2,0,3] [] [] t89606 = true := by
  decide +kernel
def t89605 : CertTree := (.conflictDup 1 4 4 7)
theorem t89605_ok : checkTreeNode 12 85 11 [1,4,10,8,6,9,7,0,2,0,3] [] [] t89605 = true := by
  decide +kernel
def t89604 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89604_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,7,0,2,0,3] [10] [] t89604 = true := by
  decide +kernel
def t89603 : CertTree := (.conflictDup 0 3 9 11)
theorem t89603_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,7,0,2,10,3] [] [] t89603 = true := by
  decide +kernel
def t89602 : CertTree := (.conflictDup 1 3 7 9)
theorem t89602_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,7,10,2,0,3] [] [] t89602 = true := by
  decide +kernel
def t89601 : CertTree := (.conflictDup 3 5 5 7)
theorem t89601_ok : checkTreeNode 12 85 11 [1,4,8,10,6,9,7,0,2,0,3] [] [] t89601 = true := by
  decide +kernel
def t89600 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89600_ok : checkTreeNode 12 85 11 [1,4,8,0,6,9,7,0,2,0,3] [10] [] t89600 = true := by
  decide +kernel
def t89599 : CertTree := (.branch false t126559 [(2,t126560),(6,t126561),(9,t126562)])
theorem t89599_ok : checkTreeNode 12 85 11 [1,4,0,9,6,7,0,8,2,0,3] [] [] t89599 = true := by
  dsimp only [t89599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126559_ok,t126560_ok,t126561_ok,t126562_ok]
  decide +kernel
def t89598 : CertTree := (.conflictDup 4 6 9 11)
theorem t89598_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,9,2,10,3] [] [] t89598 = true := by
  decide +kernel
def t89597 : CertTree := (.conflictDup 3 6 6 9)
theorem t89597_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,10,9,2,0,3] [] [] t89597 = true := by
  decide +kernel
def t89596 : CertTree := (.conflictDup 1 3 3 5)
theorem t89596_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,0,9,2,0,3] [] [] t89596 = true := by
  decide +kernel
def t89595 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89595_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,0,9,2,0,3] [10] [] t89595 = true := by
  decide +kernel
def t89594 : CertTree := (.conflictDup 4 6 9 11)
theorem t89594_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,9,0,2,10,3] [] [] t89594 = true := by
  decide +kernel
def t89593 : CertTree := (.conflictDup 3 6 6 9)
theorem t89593_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,9,10,2,0,3] [] [] t89593 = true := by
  decide +kernel
def t89592 : CertTree := (.conflictDup 1 4 4 7)
theorem t89592_ok : checkTreeNode 12 85 11 [1,4,10,8,6,7,9,0,2,0,3] [] [] t89592 = true := by
  decide +kernel
def t89591 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89591_ok : checkTreeNode 12 85 11 [1,4,0,8,6,7,9,0,2,0,3] [10] [] t89591 = true := by
  decide +kernel
def t89590 : CertTree := (.branch false t126555 [(2,t126556),(6,t126557),(9,t126558)])
theorem t89590_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,0,8,2,0,3] [] [] t89590 = true := by
  dsimp only [t89590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126555_ok,t126556_ok,t126557_ok,t126558_ok]
  decide +kernel
def t89589 : CertTree := (.conflictDup 7 9 9 11)
theorem t89589_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,8,10,2,9,3] [] [] t89589 = true := by
  decide +kernel
def t89588 : CertTree := (.advance 8 10 t126554)
theorem t89588_ok : checkTreeNode 12 85 11 [1,4,0,7,6,10,8,0,2,9,3] [] [] t89588 = true := by
  dsimp only [t89588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126554_ok]
  decide +kernel
def t89587 : CertTree := (.conflictDup 1 3 8 11)
theorem t89587_ok : checkTreeNode 12 85 11 [1,4,10,7,6,0,8,0,2,9,3] [] [] t89587 = true := by
  decide +kernel
def t89586 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89586_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,8,0,2,9,3] [10] [] t89586 = true := by
  decide +kernel
def t89585 : CertTree := (.conflictDup 3 5 9 11)
theorem t89585_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,8,0,2,10,3] [] [] t89585 = true := by
  decide +kernel
def t89584 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89584_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,8,10,2,0,3] [] [] t89584 = true := by
  decide +kernel
def t89583 : CertTree := (.conflictDup 2 4 5 7)
theorem t89583_ok : checkTreeNode 12 85 11 [1,4,10,7,6,9,8,0,2,0,3] [] [] t89583 = true := by
  decide +kernel
def t89582 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89582_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,8,0,2,0,3] [10] [] t89582 = true := by
  decide +kernel
def t89581 : CertTree := (.conflictDup 3 5 9 11)
theorem t89581_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,9,2,10,3] [] [] t89581 = true := by
  decide +kernel
def t89580 : CertTree := (.conflictDup 3 6 6 9)
theorem t89580_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,10,9,2,0,3] [] [] t89580 = true := by
  decide +kernel
def t89579 : CertTree := (.conflictDup 1 3 4 6)
theorem t89579_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,0,9,2,0,3] [] [] t89579 = true := by
  decide +kernel
def t89578 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89578_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,0,9,2,0,3] [10] [] t89578 = true := by
  decide +kernel
def t89577 : CertTree := (.conflictDup 3 5 9 11)
theorem t89577_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,9,0,2,10,3] [] [] t89577 = true := by
  decide +kernel
def t89576 : CertTree := (.conflictDup 3 6 6 9)
theorem t89576_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,9,10,2,0,3] [] [] t89576 = true := by
  decide +kernel
def t89575 : CertTree := (.conflictDup 2 4 5 7)
theorem t89575_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,9,0,2,0,3] [] [] t89575 = true := by
  decide +kernel
def t89574 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89574_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,9,0,2,0,3] [10] [] t89574 = true := by
  decide +kernel
def t89573 : CertTree := (.conflictDup 4 6 8 11)
theorem t89573_ok : checkTreeNode 12 85 11 [1,4,7,0,6,9,8,0,2,10,3] [] [] t89573 = true := by
  decide +kernel
def t89572 : CertTree := (.conflictDup 0 3 7 9)
theorem t89572_ok : checkTreeNode 12 85 11 [1,4,7,0,6,9,8,10,2,0,3] [] [] t89572 = true := by
  decide +kernel
def t89571 : CertTree := (.conflictDup 2 4 5 7)
theorem t89571_ok : checkTreeNode 12 85 11 [1,4,7,10,6,9,8,0,2,0,3] [] [] t89571 = true := by
  decide +kernel
def t89570 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89570_ok : checkTreeNode 12 85 11 [1,4,7,0,6,9,8,0,2,0,3] [10] [] t89570 = true := by
  decide +kernel
def t89569 : CertTree := (.conflictDup 0 3 8 10)
theorem t89569_ok : checkTreeNode 12 85 11 [1,4,7,0,6,8,9,0,2,10,3] [] [] t89569 = true := by
  decide +kernel
def t89568 : CertTree := (.conflictDup 0 3 7 9)
theorem t89568_ok : checkTreeNode 12 85 11 [1,4,7,0,6,8,9,10,2,0,3] [] [] t89568 = true := by
  decide +kernel
def t89567 : CertTree := (.conflictDup 2 4 5 7)
theorem t89567_ok : checkTreeNode 12 85 11 [1,4,7,10,6,8,9,0,2,0,3] [] [] t89567 = true := by
  decide +kernel
def t89566 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89566_ok : checkTreeNode 12 85 11 [1,4,7,0,6,8,9,0,2,0,3] [10] [] t89566 = true := by
  decide +kernel
def t53753 : CertTree := (.advance 9 11 t89620)
theorem t53753_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,8,0,2,7,3] [] [] t53753 = true := by
  dsimp only [t53753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89620_ok]
  decide +kernel
def t53752 : CertTree := (.branch false t89615 [(2,t89616),(3,t89617),(6,t89618),(9,t89619)])
theorem t53752_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,0,7,2,0,3] [] [] t53752 = true := by
  dsimp only [t53752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89615_ok,t89616_ok,t89617_ok,t89618_ok,t89619_ok]
  decide +kernel
def t53751 : CertTree := (.branch false t89610 [(2,t89611),(5,t89612),(6,t89613),(9,t89614)])
theorem t53751_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,0,7,2,0,3] [] [] t53751 = true := by
  dsimp only [t53751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89610_ok,t89611_ok,t89612_ok,t89613_ok,t89614_ok]
  decide +kernel
def t53750 : CertTree := (.conflictDup 7 9 9 11)
theorem t53750_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,7,9,2,8,3] [] [] t53750 = true := by
  decide +kernel
def t53749 : CertTree := (.advance 8 10 t89609)
theorem t53749_ok : checkTreeNode 12 85 10 [1,4,0,0,6,9,7,0,2,8,3] [] [] t53749 = true := by
  dsimp only [t53749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89609_ok]
  decide +kernel
def t53748 : CertTree := (.advance 8 10 t89608)
theorem t53748_ok : checkTreeNode 12 85 10 [1,4,0,9,6,0,7,0,2,8,3] [] [] t53748 = true := by
  dsimp only [t53748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89608_ok]
  decide +kernel
def t53747 : CertTree := (.conflictDup 1 3 8 11)
theorem t53747_ok : checkTreeNode 12 85 10 [1,4,9,0,6,0,7,0,2,8,3] [] [] t53747 = true := by
  decide +kernel
def t53746 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53746_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,7,0,2,8,3] [9] [] t53746 = true := by
  decide +kernel
def t53745 : CertTree := (.conflictDup 4 6 8 11)
theorem t53745_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,0,2,9,3] [] [] t53745 = true := by
  decide +kernel
def t53744 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53744_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,9,2,0,3] [] [] t53744 = true := by
  decide +kernel
def t53743 : CertTree := (.conflictDup 3 5 5 7)
theorem t53743_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,7,0,2,0,3] [] [] t53743 = true := by
  decide +kernel
def t53742 : CertTree := (.conflictDup 0 3 4 6)
theorem t53742_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,7,0,2,0,3] [] [] t53742 = true := by
  decide +kernel
def t53741 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53741_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,7,0,2,0,3] [9] [] t53741 = true := by
  decide +kernel
def t53740 : CertTree := (.conflictDup 3 5 8 11)
theorem t53740_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,7,0,2,9,3] [] [] t53740 = true := by
  decide +kernel
def t53739 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53739_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,7,9,2,0,3] [] [] t53739 = true := by
  decide +kernel
def t53738 : CertTree := (.branch false t89604 [(2,t89605),(7,t89606),(9,t89607)])
theorem t53738_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,7,0,2,0,3] [] [] t53738 = true := by
  dsimp only [t53738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89604_ok,t89605_ok,t89606_ok,t89607_ok]
  decide +kernel
def t53737 : CertTree := (.conflictDup 0 3 3 5)
theorem t53737_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,7,0,2,0,3] [] [] t53737 = true := by
  decide +kernel
def t53736 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53736_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,7,0,2,0,3] [9] [] t53736 = true := by
  decide +kernel
def t53735 : CertTree := (.conflictDup 1 3 9 11)
theorem t53735_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,0,2,9,3] [] [] t53735 = true := by
  decide +kernel
def t53734 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t53734_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,9,2,0,3] [] [] t53734 = true := by
  decide +kernel
def t53733 : CertTree := (.branch false t89600 [(3,t89601),(7,t89602),(9,t89603)])
theorem t53733_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,7,0,2,0,3] [] [] t53733 = true := by
  dsimp only [t53733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89600_ok,t89601_ok,t89602_ok,t89603_ok]
  decide +kernel
def t53732 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t53732_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,7,0,2,0,3] [] [] t53732 = true := by
  decide +kernel
def t53731 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53731_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,7,0,2,0,3] [9] [] t53731 = true := by
  decide +kernel
def t53730 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t53730_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,8,2,9,3] [] [] t53730 = true := by
  decide +kernel
def t53729 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53729_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,9,8,2,0,3] [] [] t53729 = true := by
  decide +kernel
def t53728 : CertTree := (.advance 7 9 t89599)
theorem t53728_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,0,8,2,0,3] [] [] t53728 = true := by
  dsimp only [t53728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89599_ok]
  decide +kernel
def t53727 : CertTree := (.conflictDup 1 3 4 6)
theorem t53727_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,0,8,2,0,3] [] [] t53727 = true := by
  decide +kernel
def t53726 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t53726_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,0,8,2,0,3] [9] [] t53726 = true := by
  decide +kernel
def t53725 : CertTree := (.dual 4 [(1,p 0x12840b1c318818c2),(1,p 0x25081618c6)] [])
theorem t53725_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,0,2,9,3] [] [] t53725 = true := by
  decide +kernel
def t53724 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53724_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,9,2,0,3] [] [] t53724 = true := by
  decide +kernel
def t53723 : CertTree := (.conflictDup 3 5 5 7)
theorem t53723_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,8,0,2,0,3] [] [] t53723 = true := by
  decide +kernel
def t53722 : CertTree := (.conflictDup 1 3 4 6)
theorem t53722_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,8,0,2,0,3] [] [] t53722 = true := by
  decide +kernel
def t53721 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53721_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,8,0,2,0,3] [9] [] t53721 = true := by
  decide +kernel
def t53720 : CertTree := (.conflictDup 3 5 8 11)
theorem t53720_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,0,2,9,3] [] [] t53720 = true := by
  decide +kernel
def t53719 : CertTree := (.branch false t89595 [(2,t89596),(6,t89597),(9,t89598)])
theorem t53719_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,9,2,0,3] [] [] t53719 = true := by
  dsimp only [t53719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89595_ok,t89596_ok,t89597_ok,t89598_ok]
  decide +kernel
def t53718 : CertTree := (.branch false t89591 [(2,t89592),(7,t89593),(9,t89594)])
theorem t53718_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,9,0,2,0,3] [] [] t53718 = true := by
  dsimp only [t53718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89591_ok,t89592_ok,t89593_ok,t89594_ok]
  decide +kernel
def t53717 : CertTree := (.conflictDup 1 3 4 6)
theorem t53717_ok : checkTreeNode 12 85 10 [1,4,9,8,6,7,0,0,2,0,3] [] [] t53717 = true := by
  decide +kernel
def t53716 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53716_ok : checkTreeNode 12 85 10 [1,4,0,8,6,7,0,0,2,0,3] [9] [] t53716 = true := by
  decide +kernel
def t53715 : CertTree := (.dual 10003 [(1429,p 0x1344631431882c418820c2),(2857,p 0x1e318c)] [])
theorem t53715_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,8,2,9,3] [] [] t53715 = true := by
  decide +kernel
def t53714 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53714_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,9,8,2,0,3] [] [] t53714 = true := by
  decide +kernel
def t53713 : CertTree := (.advance 7 9 t89590)
theorem t53713_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,0,8,2,0,3] [] [] t53713 = true := by
  dsimp only [t53713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89590_ok]
  decide +kernel
def t53712 : CertTree := (.conflictDup 1 3 3 5)
theorem t53712_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,0,8,2,0,3] [] [] t53712 = true := by
  decide +kernel
def t53711 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t53711_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,0,8,2,0,3] [9] [] t53711 = true := by
  decide +kernel
def t53710 : CertTree := (.branch false t89586 [(2,t89587),(5,t89588),(7,t89589)])
theorem t53710_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,8,0,2,9,3] [] [] t53710 = true := by
  dsimp only [t53710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89586_ok,t89587_ok,t89588_ok,t89589_ok]
  decide +kernel
def t53709 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t53709_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,8,9,2,0,3] [] [] t53709 = true := by
  decide +kernel
def t53708 : CertTree := (.branch false t89582 [(2,t89583),(7,t89584),(9,t89585)])
theorem t53708_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,8,0,2,0,3] [] [] t53708 = true := by
  dsimp only [t53708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89582_ok,t89583_ok,t89584_ok,t89585_ok]
  decide +kernel
def t53707 : CertTree := (.conflictDup 1 3 3 5)
theorem t53707_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,8,0,2,0,3] [] [] t53707 = true := by
  decide +kernel
def t53706 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53706_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,8,0,2,0,3] [9] [] t53706 = true := by
  decide +kernel
def t53705 : CertTree := (.conflictDup 4 6 8 11)
theorem t53705_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,0,2,9,3] [] [] t53705 = true := by
  decide +kernel
def t53704 : CertTree := (.branch false t89578 [(2,t89579),(6,t89580),(9,t89581)])
theorem t53704_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,9,2,0,3] [] [] t53704 = true := by
  dsimp only [t53704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89578_ok,t89579_ok,t89580_ok,t89581_ok]
  decide +kernel
def t53703 : CertTree := (.branch false t89574 [(2,t89575),(7,t89576),(9,t89577)])
theorem t53703_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,9,0,2,0,3] [] [] t53703 = true := by
  dsimp only [t53703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89574_ok,t89575_ok,t89576_ok,t89577_ok]
  decide +kernel
def t53702 : CertTree := (.conflictDup 0 3 4 6)
theorem t53702_ok : checkTreeNode 12 85 10 [1,4,9,7,6,8,0,0,2,0,3] [] [] t53702 = true := by
  decide +kernel
def t53701 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53701_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,0,0,2,0,3] [9] [] t53701 = true := by
  decide +kernel
def t53700 : CertTree := (.conflictDup 0 3 9 11)
theorem t53700_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,0,8,2,9,3] [] [] t53700 = true := by
  decide +kernel
def t53699 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831468a41852082902),(834,p 0xb96a48f1cc5162106)] [])
theorem t53699_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,9,8,2,0,3] [] [] t53699 = true := by
  decide +kernel
def t53698 : CertTree := (.dual 9999 [(952,p 0xb96a48b520992730739468a41852082902),(1429,p 0xb94a48739c2108),(1905,p 0x39ce)] [])
theorem t53698_ok : checkTreeNode 12 85 10 [1,4,7,0,6,9,0,8,2,0,3] [] [] t53698 = true := by
  decide +kernel
def t53697 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t53697_ok : checkTreeNode 12 85 10 [1,4,7,9,6,0,0,8,2,0,3] [] [] t53697 = true := by
  decide +kernel
def t53696 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t53696_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,0,8,2,0,3] [9] [] t53696 = true := by
  decide +kernel
def t53695 : CertTree := (.conflictDup 0 3 9 11)
theorem t53695_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,8,0,2,9,3] [] [] t53695 = true := by
  decide +kernel
def t53694 : CertTree := (.conflictDup 1 3 7 9)
theorem t53694_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,8,9,2,0,3] [] [] t53694 = true := by
  decide +kernel
def t53693 : CertTree := (.branch false t89570 [(3,t89571),(7,t89572),(9,t89573)])
theorem t53693_ok : checkTreeNode 12 85 10 [1,4,7,0,6,9,8,0,2,0,3] [] [] t53693 = true := by
  dsimp only [t53693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89570_ok,t89571_ok,t89572_ok,t89573_ok]
  decide +kernel
def t53692 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53692_ok : checkTreeNode 12 85 10 [1,4,7,9,6,0,8,0,2,0,3] [] [] t53692 = true := by
  decide +kernel
def t53691 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53691_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,8,0,2,0,3] [9] [] t53691 = true := by
  decide +kernel
def t53690 : CertTree := (.conflictDup 0 3 9 11)
theorem t53690_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,0,2,9,3] [] [] t53690 = true := by
  decide +kernel
def t53689 : CertTree := (.conflictDup 1 3 7 9)
theorem t53689_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,9,2,0,3] [] [] t53689 = true := by
  decide +kernel
def t53688 : CertTree := (.branch false t89566 [(3,t89567),(7,t89568),(9,t89569)])
theorem t53688_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,9,0,2,0,3] [] [] t53688 = true := by
  dsimp only [t53688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89566_ok,t89567_ok,t89568_ok,t89569_ok]
  decide +kernel
def t53687 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t53687_ok : checkTreeNode 12 85 10 [1,4,7,9,6,8,0,0,2,0,3] [] [] t53687 = true := by
  decide +kernel
def t53686 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t53686_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,0,2,0,3] [9] [] t53686 = true := by
  decide +kernel
def t28606 : CertTree := (.conflictDup 7 9 9 11)
theorem t28606_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,8,2,7,3] [] [] t28606 = true := by
  decide +kernel
def t28605 : CertTree := (.advance 8 10 t53753)
theorem t28605_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,0,2,7,3] [] [] t28605 = true := by
  dsimp only [t28605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53753_ok]
  decide +kernel
def t28604 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t28604_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,0,2,7,3] [] [] t28604 = true := by
  decide +kernel
def t28603 : CertTree := (.dual 4 [(1,p 0x99e318c1c318818c2),(1,p 0x113c631818c6),(1,p 0x89e318c),(1,p 0x1e318c)] [])
theorem t28603_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,0,2,7,3] [] [] t28603 = true := by
  decide +kernel
def t28602 : CertTree := (.conflictDup 1 3 8 11)
theorem t28602_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,0,2,7,3] [] [] t28602 = true := by
  decide +kernel
def t28601 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t28601_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,0,2,7,3] [8] [] t28601 = true := by
  decide +kernel
def t28600 : CertTree := (.dual 4 [(1,p 0x2678c628d24318818c2)] [])
theorem t28600_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,7,2,8,3] [] [] t28600 = true := by
  decide +kernel
def t28599 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28599_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,8,7,2,0,3] [] [] t28599 = true := by
  decide +kernel
def t28598 : CertTree := (.advance 7 9 t53752)
theorem t28598_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,0,7,2,0,3] [] [] t28598 = true := by
  dsimp only [t28598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53752_ok]
  decide +kernel
def t28597 : CertTree := (.advance 7 9 t53751)
theorem t28597_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,0,7,2,0,3] [] [] t28597 = true := by
  dsimp only [t28597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53751_ok]
  decide +kernel
def t28596 : CertTree := (.dual 10000 [(526,p 0x172d4916a4154c831468a41852082902),(351,p 0x172d4916a4134c731468a41852082902),(702,p 0x5cb5245a904cf18c5162106),(1228,p 0x318c)] [])
theorem t28596_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,0,7,2,0,3] [] [] t28596 = true := by
  decide +kernel
def t28595 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t28595_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,0,7,2,0,3] [8] [] t28595 = true := by
  decide +kernel
def t28594 : CertTree := (.branch false t53746 [(2,t53747),(3,t53748),(5,t53749),(7,t53750)])
theorem t28594_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,0,2,8,3] [] [] t28594 = true := by
  dsimp only [t28594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53746_ok,t53747_ok,t53748_ok,t53749_ok,t53750_ok]
  decide +kernel
def t28593 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28593_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,8,2,0,3] [] [] t28593 = true := by
  decide +kernel
def t28592 : CertTree := (.branch false t53741 [(2,t53742),(3,t53743),(7,t53744),(9,t53745)])
theorem t28592_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,7,0,2,0,3] [] [] t28592 = true := by
  dsimp only [t28592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53741_ok,t53742_ok,t53743_ok,t53744_ok,t53745_ok]
  decide +kernel
def t28591 : CertTree := (.branch false t53736 [(2,t53737),(5,t53738),(7,t53739),(9,t53740)])
theorem t28591_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,7,0,2,0,3] [] [] t28591 = true := by
  dsimp only [t28591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53736_ok,t53737_ok,t53738_ok,t53739_ok,t53740_ok]
  decide +kernel
def t28590 : CertTree := (.branch false t53731 [(3,t53732),(5,t53733),(7,t53734),(9,t53735)])
theorem t28590_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,7,0,2,0,3] [] [] t28590 = true := by
  dsimp only [t28590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53731_ok,t53732_ok,t53733_ok,t53734_ok,t53735_ok]
  decide +kernel
def t28589 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28589_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,7,0,2,0,3] [8] [] t28589 = true := by
  decide +kernel
def t28588 : CertTree := (.conflictDup 4 6 8 11)
theorem t28588_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,0,2,8,3] [] [] t28588 = true := by
  decide +kernel
def t28587 : CertTree := (.branch false t53726 [(2,t53727),(3,t53728),(6,t53729),(9,t53730)])
theorem t28587_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,8,2,0,3] [] [] t28587 = true := by
  dsimp only [t28587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53726_ok,t53727_ok,t53728_ok,t53729_ok,t53730_ok]
  decide +kernel
def t28586 : CertTree := (.branch false t53721 [(2,t53722),(3,t53723),(7,t53724),(9,t53725)])
theorem t28586_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,8,0,2,0,3] [] [] t28586 = true := by
  dsimp only [t28586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53721_ok,t53722_ok,t53723_ok,t53724_ok,t53725_ok]
  decide +kernel
def t28585 : CertTree := (.branch false t53716 [(2,t53717),(6,t53718),(7,t53719),(9,t53720)])
theorem t28585_ok : checkTreeNode 12 85 9 [1,4,0,8,6,7,0,0,2,0,3] [] [] t28585 = true := by
  dsimp only [t28585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53716_ok,t53717_ok,t53718_ok,t53719_ok,t53720_ok]
  decide +kernel
def t28584 : CertTree := (.conflictDup 0 3 4 6)
theorem t28584_ok : checkTreeNode 12 85 9 [1,4,8,0,6,7,0,0,2,0,3] [] [] t28584 = true := by
  decide +kernel
def t28583 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28583_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,0,0,2,0,3] [8] [] t28583 = true := by
  decide +kernel
def t28582 : CertTree := (.conflictDup 3 5 8 11)
theorem t28582_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,0,2,8,3] [] [] t28582 = true := by
  decide +kernel
def t28581 : CertTree := (.branch false t53711 [(2,t53712),(5,t53713),(6,t53714),(9,t53715)])
theorem t28581_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,8,2,0,3] [] [] t28581 = true := by
  dsimp only [t28581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53711_ok,t53712_ok,t53713_ok,t53714_ok,t53715_ok]
  decide +kernel
def t28580 : CertTree := (.branch false t53706 [(2,t53707),(5,t53708),(7,t53709),(9,t53710)])
theorem t28580_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,8,0,2,0,3] [] [] t28580 = true := by
  dsimp only [t28580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53706_ok,t53707_ok,t53708_ok,t53709_ok,t53710_ok]
  decide +kernel
def t28579 : CertTree := (.branch false t53701 [(2,t53702),(6,t53703),(7,t53704),(9,t53705)])
theorem t28579_ok : checkTreeNode 12 85 9 [1,4,0,7,6,8,0,0,2,0,3] [] [] t28579 = true := by
  dsimp only [t28579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53701_ok,t53702_ok,t53703_ok,t53704_ok,t53705_ok]
  decide +kernel
def t28578 : CertTree := (.conflictDup 0 3 3 5)
theorem t28578_ok : checkTreeNode 12 85 9 [1,4,8,7,6,0,0,0,2,0,3] [] [] t28578 = true := by
  decide +kernel
def t28577 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28577_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,0,0,2,0,3] [8] [] t28577 = true := by
  decide +kernel
def t28576 : CertTree := (.conflictDup 1 3 9 11)
theorem t28576_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,0,2,8,3] [] [] t28576 = true := by
  decide +kernel
def t28575 : CertTree := (.branch false t53696 [(3,t53697),(5,t53698),(6,t53699),(9,t53700)])
theorem t28575_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,8,2,0,3] [] [] t28575 = true := by
  dsimp only [t28575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53696_ok,t53697_ok,t53698_ok,t53699_ok,t53700_ok]
  decide +kernel
def t28574 : CertTree := (.branch false t53691 [(3,t53692),(5,t53693),(7,t53694),(9,t53695)])
theorem t28574_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,8,0,2,0,3] [] [] t28574 = true := by
  dsimp only [t28574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53691_ok,t53692_ok,t53693_ok,t53694_ok,t53695_ok]
  decide +kernel
def t28573 : CertTree := (.branch false t53686 [(3,t53687),(6,t53688),(7,t53689),(9,t53690)])
theorem t28573_ok : checkTreeNode 12 85 9 [1,4,7,0,6,8,0,0,2,0,3] [] [] t28573 = true := by
  dsimp only [t28573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53686_ok,t53687_ok,t53688_ok,t53689_ok,t53690_ok]
  decide +kernel
def t28572 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28572_ok : checkTreeNode 12 85 9 [1,4,7,8,6,0,0,0,2,0,3] [] [] t28572 = true := by
  decide +kernel
def t28571 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28571_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,0,2,0,3] [8] [] t28571 = true := by
  decide +kernel
def t14411 : CertTree := (.branch false t28601 [(2,t28602),(3,t28603),(5,t28604),(6,t28605),(7,t28606)])
theorem t14411_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,0,2,7,3] [] [] t14411 = true := by
  dsimp only [t14411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28601_ok,t28602_ok,t28603_ok,t28604_ok,t28605_ok,t28606_ok]
  decide +kernel
def t14410 : CertTree := (.branch false t28595 [(2,t28596),(3,t28597),(5,t28598),(6,t28599),(9,t28600)])
theorem t14410_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,7,2,0,3] [] [] t14410 = true := by
  dsimp only [t14410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28595_ok,t28596_ok,t28597_ok,t28598_ok,t28599_ok,t28600_ok]
  decide +kernel
def t14409 : CertTree := (.branch false t28589 [(2,t28590),(3,t28591),(5,t28592),(7,t28593),(9,t28594)])
theorem t14409_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,7,0,2,0,3] [] [] t14409 = true := by
  dsimp only [t14409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28589_ok,t28590_ok,t28591_ok,t28592_ok,t28593_ok,t28594_ok]
  decide +kernel
def t14408 : CertTree := (.branch false t28583 [(2,t28584),(3,t28585),(6,t28586),(7,t28587),(9,t28588)])
theorem t14408_ok : checkTreeNode 12 85 8 [1,4,0,0,6,7,0,0,2,0,3] [] [] t14408 = true := by
  dsimp only [t14408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28583_ok,t28584_ok,t28585_ok,t28586_ok,t28587_ok,t28588_ok]
  decide +kernel
def t14407 : CertTree := (.branch false t28577 [(2,t28578),(5,t28579),(6,t28580),(7,t28581),(9,t28582)])
theorem t14407_ok : checkTreeNode 12 85 8 [1,4,0,7,6,0,0,0,2,0,3] [] [] t14407 = true := by
  dsimp only [t14407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28577_ok,t28578_ok,t28579_ok,t28580_ok,t28581_ok,t28582_ok]
  decide +kernel
def t14406 : CertTree := (.branch false t28571 [(3,t28572),(5,t28573),(6,t28574),(7,t28575),(9,t28576)])
theorem t14406_ok : checkTreeNode 12 85 8 [1,4,7,0,6,0,0,0,2,0,3] [] [] t14406 = true := by
  dsimp only [t14406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28571_ok,t28572_ok,t28573_ok,t28574_ok,t28575_ok,t28576_ok]
  decide +kernel
def t14405 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t14405_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,0,2,0,3] [7] [] t14405 = true := by
  decide +kernel
def t6687 : CertTree := (.branch false t14405 [(2,t14406),(3,t14407),(5,t14408),(6,t14409),(7,t14410),(9,t14411)])
theorem t6687_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,0,0,2,0,3] [] [] t6687 = true := by
  dsimp only [t6687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14405_ok,t14406_ok,t14407_ok,t14408_ok,t14409_ok,t14410_ok,t14411_ok]
  decide +kernel
end Pure12L85
