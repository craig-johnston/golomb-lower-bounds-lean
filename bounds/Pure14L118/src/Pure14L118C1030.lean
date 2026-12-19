import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42975 : Forces 14 118 11 [3,1,0,0,9,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step42976 : Forces 14 118 11 [3,1,10,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x16a5113c63182908),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step42977 : Forces 14 118 11 [3,1,0,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a925534c731439882c518828c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step82152 : Forces 14 118 12 [3,1,0,0,9,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step82153 : Forces 14 118 12 [3,1,11,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step82154 : Forces 14 118 12 [3,1,0,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step130501 : Forces 14 118 13 [3,1,0,0,9,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130502 : Forces 14 118 13 [3,1,12,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130503 : Forces 14 118 13 [3,1,0,12,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step173006 : Forces 14 118 15 [3,1,0,0,9,10,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173007 : Forces 14 118 15 [3,1,14,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173008 : Forces 14 118 15 [3,1,0,14,9,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173009 : Forces 14 118 15 [3,1,0,0,9,10,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159467 : Forces 14 118 14 [3,1,0,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173007⟩, step173008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130504 : Forces 14 118 13 [3,1,0,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159467
  decide +kernel

theorem step130505 : Forces 14 118 13 [3,1,0,0,9,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step82155 : Forces 14 118 12 [3,1,0,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130502⟩, step130503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130504⟩, True.intro⟩, step130505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130506 : Forces 14 118 13 [3,1,0,0,9,10,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130507 : Forces 14 118 13 [3,1,12,0,9,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130508 : Forces 14 118 13 [3,1,0,12,9,10,0,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939439c834618830c2),(370,p 0xa52839ce1c318818c2),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step173010 : Forces 14 118 15 [3,1,0,0,9,10,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173011 : Forces 14 118 15 [3,1,14,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173012 : Forces 14 118 15 [3,1,0,14,9,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173013 : Forces 14 118 15 [3,1,0,0,9,10,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159468 : Forces 14 118 14 [3,1,0,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173011⟩, step173012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130509 : Forces 14 118 13 [3,1,0,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159468
  decide +kernel

theorem step130510 : Forces 14 118 13 [3,1,0,0,9,10,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step82156 : Forces 14 118 12 [3,1,0,0,9,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130507⟩, step130508⟩, True.intro⟩, True.intro⟩, step130509⟩, True.intro⟩, True.intro⟩, step130510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82157 : Forces 14 118 12 [3,1,0,0,9,10,0,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step42978 : Forces 14 118 11 [3,1,0,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82153⟩, step82154⟩, True.intro⟩, True.intro⟩, step82155⟩, step82156⟩, True.intro⟩, step82157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82158 : Forces 14 118 12 [3,1,0,0,9,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step82159 : Forces 14 118 12 [3,1,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130511 : Forces 14 118 13 [3,1,0,11,9,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130512 : Forces 14 118 13 [3,1,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130513 : Forces 14 118 13 [3,1,0,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step173014 : Forces 14 118 15 [3,1,0,11,9,0,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step173015 : Forces 14 118 15 [3,1,14,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184741 : Forces 14 118 17 [3,1,0,11,9,14,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184742 : Forces 14 118 17 [3,1,16,11,9,14,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step184743 : Forces 14 118 17 [3,1,0,11,9,14,10,12,6,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step180423 : Forces 14 118 16 [3,1,0,11,9,14,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173016 : Forces 14 118 15 [3,1,0,11,9,14,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180423
  decide +kernel

theorem step173017 : Forces 14 118 15 [3,1,0,11,9,0,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159469 : Forces 14 118 14 [3,1,0,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173015⟩, True.intro⟩, True.intro⟩, step173016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130514 : Forces 14 118 13 [3,1,0,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159469
  decide +kernel

theorem step130515 : Forces 14 118 13 [3,1,0,11,9,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step82160 : Forces 14 118 12 [3,1,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130512⟩, True.intro⟩, True.intro⟩, step130513⟩, True.intro⟩, step130514⟩, True.intro⟩, step130515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130516 : Forces 14 118 13 [3,1,0,0,9,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130517 : Forces 14 118 13 [3,1,12,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130518 : Forces 14 118 13 [3,1,0,12,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step173018 : Forces 14 118 15 [3,1,0,0,9,11,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173019 : Forces 14 118 15 [3,1,14,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184744 : Forces 14 118 17 [3,1,0,14,9,11,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184745 : Forces 14 118 17 [3,1,16,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step184746 : Forces 14 118 17 [3,1,0,14,9,11,10,12,6,16,8,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step180424 : Forces 14 118 16 [3,1,0,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173020 : Forces 14 118 15 [3,1,0,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180424
  decide +kernel

theorem step173021 : Forces 14 118 15 [3,1,0,0,9,11,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159470 : Forces 14 118 14 [3,1,0,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173019⟩, step173020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130519 : Forces 14 118 13 [3,1,0,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159470
  decide +kernel

theorem step130520 : Forces 14 118 13 [3,1,0,0,9,11,10,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step82161 : Forces 14 118 12 [3,1,0,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130517⟩, step130518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130519⟩, True.intro⟩, step130520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130521 : Forces 14 118 13 [3,1,0,0,9,0,10,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step130522 : Forces 14 118 13 [3,1,12,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130523 : Forces 14 118 13 [3,1,0,12,9,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130524 : Forces 14 118 13 [3,1,0,0,9,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step130525 : Forces 14 118 13 [3,1,0,0,9,0,10,11,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step82162 : Forces 14 118 12 [3,1,0,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130522⟩, step130523⟩, True.intro⟩, step130524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82163 : Forces 14 118 12 [3,1,0,0,9,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42979 : Forces 14 118 11 [3,1,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82159⟩, step82160⟩, True.intro⟩, step82161⟩, True.intro⟩, step82162⟩, True.intro⟩, step82163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82164 : Forces 14 118 12 [3,1,0,0,9,0,0,10,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step82165 : Forces 14 118 12 [3,1,11,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step82166 : Forces 14 118 12 [3,1,0,11,9,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1b354916a4134c831439882c518828c2),(477,p 0x294a1e318c1c318818c2),(952,p 0x1e318c)] ?_
  decide +kernel

theorem step130526 : Forces 14 118 13 [3,1,0,0,9,11,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130527 : Forces 14 118 13 [3,1,12,0,9,11,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130528 : Forces 14 118 13 [3,1,0,12,9,11,0,10,6,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939439c834618830c2),(370,p 0xa52839ce1c318818c2),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step130529 : Forces 14 118 13 [3,1,0,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x366a92354814a38f2c518828c2),(1333,p 0x14a50b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step130530 : Forces 14 118 13 [3,1,0,0,9,11,0,10,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step82167 : Forces 14 118 12 [3,1,0,0,9,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130527⟩, step130528⟩, True.intro⟩, True.intro⟩, step130529⟩, True.intro⟩, True.intro⟩, step130530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130531 : Forces 14 118 13 [3,1,0,0,9,0,11,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step130532 : Forces 14 118 13 [3,1,12,0,9,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130533 : Forces 14 118 13 [3,1,0,12,9,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130534 : Forces 14 118 13 [3,1,0,0,9,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step130535 : Forces 14 118 13 [3,1,0,0,9,0,11,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step82168 : Forces 14 118 12 [3,1,0,0,9,0,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130532⟩, step130533⟩, True.intro⟩, step130534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82169 : Forces 14 118 12 [3,1,0,0,9,0,0,10,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step42980 : Forces 14 118 11 [3,1,0,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82165⟩, step82166⟩, True.intro⟩, step82167⟩, step82168⟩, True.intro⟩, True.intro⟩, step82169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42981 : Forces 14 118 11 [3,1,0,0,9,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step22650 : Forces 14 118 10 [3,1,0,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42976⟩, step42977⟩, True.intro⟩, step42978⟩, step42979⟩, step42980⟩, True.intro⟩, step42981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42982 : Forces 14 118 11 [3,1,0,0,0,9,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step42983 : Forces 14 118 11 [3,1,10,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x366a9255324e61e68a41852082902),(1,p 0x52944d11ce61a2108)] ?_
  decide +kernel

theorem step82170 : Forces 14 118 12 [3,1,0,10,0,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step82171 : Forces 14 118 12 [3,1,11,10,0,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130536 : Forces 14 118 13 [3,1,0,10,11,9,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step130537 : Forces 14 118 13 [3,1,12,10,11,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130538 : Forces 14 118 13 [3,1,0,10,11,9,12,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step173022 : Forces 14 118 15 [3,1,0,10,11,9,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173023 : Forces 14 118 15 [3,1,14,10,11,9,0,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184747 : Forces 14 118 17 [3,1,0,10,11,9,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184748 : Forces 14 118 17 [3,1,16,10,11,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step184749 : Forces 14 118 17 [3,1,0,10,11,9,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 8 12 35 ?_
  decide +kernel

theorem step180425 : Forces 14 118 16 [3,1,0,10,11,9,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173024 : Forces 14 118 15 [3,1,0,10,11,9,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180425
  decide +kernel

theorem step173025 : Forces 14 118 15 [3,1,0,10,11,9,0,12,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step159471 : Forces 14 118 14 [3,1,0,10,11,9,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173024⟩, True.intro⟩, True.intro⟩, step173025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130539 : Forces 14 118 13 [3,1,0,10,11,9,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159471
  decide +kernel

theorem step130540 : Forces 14 118 13 [3,1,0,10,11,9,0,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step82172 : Forces 14 118 12 [3,1,0,10,11,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130538⟩, step130539⟩, True.intro⟩, step130540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130541 : Forces 14 118 13 [3,1,0,10,0,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130542 : Forces 14 118 13 [3,1,12,10,0,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130543 : Forces 14 118 13 [3,1,0,10,12,9,11,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step173026 : Forces 14 118 15 [3,1,0,10,0,9,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173027 : Forces 14 118 15 [3,1,14,10,0,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173028 : Forces 14 118 15 [3,1,0,10,14,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step173029 : Forces 14 118 15 [3,1,0,10,0,9,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159472 : Forces 14 118 14 [3,1,0,10,0,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173027⟩, True.intro⟩, step173028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130544 : Forces 14 118 13 [3,1,0,10,0,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159472
  decide +kernel

theorem step130545 : Forces 14 118 13 [3,1,0,10,0,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82173 : Forces 14 118 12 [3,1,0,10,0,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130542⟩, True.intro⟩, step130543⟩, True.intro⟩, True.intro⟩, step130544⟩, True.intro⟩, step130545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130546 : Forces 14 118 13 [3,1,0,10,0,9,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130547 : Forces 14 118 13 [3,1,12,10,0,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173030 : Forces 14 118 15 [3,1,0,10,12,9,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173031 : Forces 14 118 15 [3,1,14,10,12,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173032 : Forces 14 118 15 [3,1,0,10,12,9,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step173033 : Forces 14 118 15 [3,1,0,10,12,9,0,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159473 : Forces 14 118 14 [3,1,0,10,12,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173032⟩, True.intro⟩, True.intro⟩, step173033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130548 : Forces 14 118 13 [3,1,0,10,12,9,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159473
  decide +kernel

theorem step173034 : Forces 14 118 15 [3,1,0,10,0,9,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173035 : Forces 14 118 15 [3,1,14,10,0,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173036 : Forces 14 118 15 [3,1,0,10,14,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step173037 : Forces 14 118 15 [3,1,0,10,0,9,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159474 : Forces 14 118 14 [3,1,0,10,0,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173035⟩, True.intro⟩, step173036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130549 : Forces 14 118 13 [3,1,0,10,0,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159474
  decide +kernel

theorem step130550 : Forces 14 118 13 [3,1,0,10,0,9,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82174 : Forces 14 118 12 [3,1,0,10,0,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130547⟩, True.intro⟩, step130548⟩, True.intro⟩, step130549⟩, True.intro⟩, True.intro⟩, step130550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82175 : Forces 14 118 12 [3,1,0,10,0,9,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42984 : Forces 14 118 11 [3,1,0,10,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82171⟩, True.intro⟩, step82172⟩, True.intro⟩, step82173⟩, step82174⟩, True.intro⟩, step82175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82176 : Forces 14 118 12 [3,1,0,0,10,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step82177 : Forces 14 118 12 [3,1,11,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130551 : Forces 14 118 13 [3,1,0,11,10,9,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step130552 : Forces 14 118 13 [3,1,12,11,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130553 : Forces 14 118 13 [3,1,0,11,10,9,12,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step173038 : Forces 14 118 15 [3,1,0,11,10,9,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173039 : Forces 14 118 15 [3,1,14,11,10,9,0,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184750 : Forces 14 118 17 [3,1,0,11,10,9,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184751 : Forces 14 118 17 [3,1,16,11,10,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step184752 : Forces 14 118 17 [3,1,0,11,10,9,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 8 12 35 ?_
  decide +kernel

theorem step180426 : Forces 14 118 16 [3,1,0,11,10,9,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173040 : Forces 14 118 15 [3,1,0,11,10,9,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180426
  decide +kernel

theorem step173041 : Forces 14 118 15 [3,1,0,11,10,9,0,12,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step159475 : Forces 14 118 14 [3,1,0,11,10,9,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173040⟩, True.intro⟩, True.intro⟩, step173041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130554 : Forces 14 118 13 [3,1,0,11,10,9,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159475
  decide +kernel

theorem step130555 : Forces 14 118 13 [3,1,0,11,10,9,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step82178 : Forces 14 118 12 [3,1,0,11,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130553⟩, step130554⟩, True.intro⟩, step130555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130556 : Forces 14 118 13 [3,1,0,0,10,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130557 : Forces 14 118 13 [3,1,12,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173042 : Forces 14 118 15 [3,1,0,12,10,9,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173043 : Forces 14 118 15 [3,1,14,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173044 : Forces 14 118 15 [3,1,0,12,10,9,11,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step173045 : Forces 14 118 15 [3,1,0,12,10,9,11,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159476 : Forces 14 118 14 [3,1,0,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173044⟩, True.intro⟩, step173045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130558 : Forces 14 118 13 [3,1,0,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159476
  decide +kernel

theorem step173046 : Forces 14 118 15 [3,1,0,0,10,9,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173047 : Forces 14 118 15 [3,1,14,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184753 : Forces 14 118 17 [3,1,0,14,10,9,11,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184754 : Forces 14 118 17 [3,1,16,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step184755 : Forces 14 118 17 [3,1,0,14,10,9,11,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step180427 : Forces 14 118 16 [3,1,0,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173048 : Forces 14 118 15 [3,1,0,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180427
  decide +kernel

theorem step173049 : Forces 14 118 15 [3,1,0,0,10,9,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159477 : Forces 14 118 14 [3,1,0,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173047⟩, step173048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130559 : Forces 14 118 13 [3,1,0,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159477
  decide +kernel

theorem step130560 : Forces 14 118 13 [3,1,0,0,10,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82179 : Forces 14 118 12 [3,1,0,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130557⟩, step130558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130559⟩, True.intro⟩, step130560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130561 : Forces 14 118 13 [3,1,0,0,10,9,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130562 : Forces 14 118 13 [3,1,12,0,10,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173050 : Forces 14 118 15 [3,1,0,12,10,9,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173051 : Forces 14 118 15 [3,1,14,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173052 : Forces 14 118 15 [3,1,0,12,10,9,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step173053 : Forces 14 118 15 [3,1,0,12,10,9,0,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159478 : Forces 14 118 14 [3,1,0,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173052⟩, True.intro⟩, True.intro⟩, step173053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130563 : Forces 14 118 13 [3,1,0,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159478
  decide +kernel

theorem step173054 : Forces 14 118 15 [3,1,0,0,10,9,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173055 : Forces 14 118 15 [3,1,14,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184756 : Forces 14 118 17 [3,1,0,14,10,9,12,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184757 : Forces 14 118 17 [3,1,16,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step184758 : Forces 14 118 17 [3,1,0,14,10,9,12,11,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step180428 : Forces 14 118 16 [3,1,0,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173056 : Forces 14 118 15 [3,1,0,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180428
  decide +kernel

theorem step173057 : Forces 14 118 15 [3,1,0,0,10,9,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159479 : Forces 14 118 14 [3,1,0,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173055⟩, step173056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130564 : Forces 14 118 13 [3,1,0,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159479
  decide +kernel

theorem step130565 : Forces 14 118 13 [3,1,0,0,10,9,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step82180 : Forces 14 118 12 [3,1,0,0,10,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130562⟩, step130563⟩, True.intro⟩, True.intro⟩, step130564⟩, True.intro⟩, True.intro⟩, step130565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82181 : Forces 14 118 12 [3,1,0,0,10,9,0,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step42985 : Forces 14 118 11 [3,1,0,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82177⟩, step82178⟩, True.intro⟩, True.intro⟩, step82179⟩, step82180⟩, True.intro⟩, step82181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82182 : Forces 14 118 12 [3,1,0,0,0,9,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step82183 : Forces 14 118 12 [3,1,11,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130566 : Forces 14 118 13 [3,1,0,11,0,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130567 : Forces 14 118 13 [3,1,12,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173058 : Forces 14 118 15 [3,1,0,11,12,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173059 : Forces 14 118 15 [3,1,14,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184759 : Forces 14 118 17 [3,1,0,11,12,9,10,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184760 : Forces 14 118 17 [3,1,16,11,12,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step184761 : Forces 14 118 17 [3,1,0,11,12,9,10,14,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step180429 : Forces 14 118 16 [3,1,0,11,12,9,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173060 : Forces 14 118 15 [3,1,0,11,12,9,10,14,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180429
  decide +kernel

theorem step173061 : Forces 14 118 15 [3,1,0,11,12,9,10,0,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step159480 : Forces 14 118 14 [3,1,0,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173060⟩, True.intro⟩, step173061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130568 : Forces 14 118 13 [3,1,0,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159480
  decide +kernel

theorem step173062 : Forces 14 118 15 [3,1,0,11,0,9,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173063 : Forces 14 118 15 [3,1,14,11,0,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184762 : Forces 14 118 17 [3,1,0,11,14,9,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184763 : Forces 14 118 17 [3,1,16,11,14,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step184764 : Forces 14 118 17 [3,1,0,11,14,9,10,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180430 : Forces 14 118 16 [3,1,0,11,14,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173064 : Forces 14 118 15 [3,1,0,11,14,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180430
  decide +kernel

theorem step173065 : Forces 14 118 15 [3,1,0,11,0,9,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159481 : Forces 14 118 14 [3,1,0,11,0,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173063⟩, True.intro⟩, step173064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130569 : Forces 14 118 13 [3,1,0,11,0,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159481
  decide +kernel

theorem step130570 : Forces 14 118 13 [3,1,0,11,0,9,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82184 : Forces 14 118 12 [3,1,0,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130567⟩, True.intro⟩, step130568⟩, True.intro⟩, True.intro⟩, step130569⟩, True.intro⟩, step130570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130571 : Forces 14 118 13 [3,1,0,0,11,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130572 : Forces 14 118 13 [3,1,12,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173066 : Forces 14 118 15 [3,1,0,12,11,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173067 : Forces 14 118 15 [3,1,14,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173068 : Forces 14 118 15 [3,1,0,12,11,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step173069 : Forces 14 118 15 [3,1,0,12,11,9,10,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step159482 : Forces 14 118 14 [3,1,0,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173068⟩, True.intro⟩, step173069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130573 : Forces 14 118 13 [3,1,0,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159482
  decide +kernel

theorem step173070 : Forces 14 118 15 [3,1,0,0,11,9,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step173071 : Forces 14 118 15 [3,1,14,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184765 : Forces 14 118 17 [3,1,0,14,11,9,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184766 : Forces 14 118 17 [3,1,16,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step184767 : Forces 14 118 17 [3,1,0,14,11,9,10,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180431 : Forces 14 118 16 [3,1,0,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173072 : Forces 14 118 15 [3,1,0,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180431
  decide +kernel

theorem step173073 : Forces 14 118 15 [3,1,0,0,11,9,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159483 : Forces 14 118 14 [3,1,0,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173071⟩, step173072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130574 : Forces 14 118 13 [3,1,0,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159483
  decide +kernel

theorem step130575 : Forces 14 118 13 [3,1,0,0,11,9,10,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step82185 : Forces 14 118 12 [3,1,0,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130572⟩, step130573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130574⟩, True.intro⟩, step130575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82186 : Forces 14 118 12 [3,1,0,0,0,9,10,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd52452903cd24418820c2),(1429,p 0x52943491c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step82187 : Forces 14 118 12 [3,1,0,0,0,9,10,0,6,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step42986 : Forces 14 118 11 [3,1,0,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82183⟩, step82184⟩, step82185⟩, True.intro⟩, True.intro⟩, step82186⟩, True.intro⟩, step82187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82188 : Forces 14 118 12 [3,1,0,0,0,9,0,10,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step82189 : Forces 14 118 12 [3,1,11,0,0,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130576 : Forces 14 118 13 [3,1,0,11,0,9,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130577 : Forces 14 118 13 [3,1,12,11,0,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173074 : Forces 14 118 15 [3,1,0,11,12,9,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173075 : Forces 14 118 15 [3,1,14,11,12,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173076 : Forces 14 118 15 [3,1,0,11,12,9,14,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step173077 : Forces 14 118 15 [3,1,0,11,12,9,0,10,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step159484 : Forces 14 118 14 [3,1,0,11,12,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173076⟩, True.intro⟩, True.intro⟩, step173077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130578 : Forces 14 118 13 [3,1,0,11,12,9,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159484
  decide +kernel

theorem step173078 : Forces 14 118 15 [3,1,0,11,0,9,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173079 : Forces 14 118 15 [3,1,14,11,0,9,12,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step186355 : Forces 14 118 18 [3,1,0,11,14,9,12,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186356 : Forces 14 118 18 [3,1,17,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step186357 : Forces 14 118 18 [3,1,0,11,14,9,12,10,6,17,8,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step184768 : Forces 14 118 17 [3,1,0,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step186355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180432 : Forces 14 118 16 [3,1,0,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step184768
  decide +kernel

theorem step173080 : Forces 14 118 15 [3,1,0,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180432
  decide +kernel

theorem step173081 : Forces 14 118 15 [3,1,0,11,0,9,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159485 : Forces 14 118 14 [3,1,0,11,0,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173079⟩, True.intro⟩, step173080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130579 : Forces 14 118 13 [3,1,0,11,0,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159485
  decide +kernel

theorem step130580 : Forces 14 118 13 [3,1,0,11,0,9,0,10,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82190 : Forces 14 118 12 [3,1,0,11,0,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130577⟩, True.intro⟩, step130578⟩, True.intro⟩, step130579⟩, True.intro⟩, True.intro⟩, step130580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130581 : Forces 14 118 13 [3,1,0,0,11,9,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130582 : Forces 14 118 13 [3,1,12,0,11,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step173082 : Forces 14 118 15 [3,1,0,12,11,9,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173083 : Forces 14 118 15 [3,1,14,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173084 : Forces 14 118 15 [3,1,0,12,11,9,14,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step173085 : Forces 14 118 15 [3,1,0,12,11,9,0,10,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step159486 : Forces 14 118 14 [3,1,0,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173084⟩, True.intro⟩, True.intro⟩, step173085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130583 : Forces 14 118 13 [3,1,0,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159486
  decide +kernel

theorem step130584 : Forces 14 118 13 [3,1,0,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x366a92354814a38f2c518828c2),(1333,p 0x14a5091c318818c2),(2000,p 0x2108)] ?_
  decide +kernel

theorem step130585 : Forces 14 118 13 [3,1,0,0,11,9,0,10,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step82191 : Forces 14 118 12 [3,1,0,0,11,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130582⟩, step130583⟩, True.intro⟩, True.intro⟩, step130584⟩, True.intro⟩, True.intro⟩, step130585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82192 : Forces 14 118 12 [3,1,0,0,0,9,11,10,6,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd52452903cd24418820c2),(1429,p 0x52943491c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step82193 : Forces 14 118 12 [3,1,0,0,0,9,0,10,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42987 : Forces 14 118 11 [3,1,0,0,0,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82189⟩, step82190⟩, step82191⟩, True.intro⟩, step82192⟩, True.intro⟩, True.intro⟩, step82193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42988 : Forces 14 118 11 [3,1,0,0,0,9,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22651 : Forces 14 118 10 [3,1,0,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42983⟩, step42984⟩, step42985⟩, True.intro⟩, step42986⟩, step42987⟩, True.intro⟩, step42988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
