import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31798 : Forces 14 118 11 [1,3,0,0,6,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58728 : Forces 14 118 12 [1,3,10,0,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step58729 : Forces 14 118 12 [1,3,10,11,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step100714 : Forces 14 118 13 [1,3,10,0,6,11,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step100715 : Forces 14 118 13 [1,3,10,12,6,11,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step175987 : Forces 14 118 16 [1,3,10,0,6,11,8,12,9,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step175988 : Forces 14 118 16 [1,3,10,15,6,11,8,12,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step182143 : Forces 14 118 17 [1,3,10,0,6,11,8,12,9,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182144 : Forces 14 118 17 [1,3,10,16,6,11,8,12,9,15,0,5,2] [] Required := by
  refine collision 0 5 7 10 36 ?_
  decide +kernel

theorem step182145 : Forces 14 118 17 [1,3,10,0,6,11,8,12,9,15,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step175989 : Forces 14 118 16 [1,3,10,0,6,11,8,12,9,15,0,5,2] [] Required := by
  refine splitGap ?_ step182143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175990 : Forces 14 118 16 [1,3,10,0,6,11,8,12,9,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165565 : Forces 14 118 15 [1,3,10,0,6,11,8,12,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step175987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175989⟩, step175990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141291 : Forces 14 118 14 [1,3,10,0,6,11,8,12,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165565
  decide +kernel

theorem step100716 : Forces 14 118 13 [1,3,10,0,6,11,8,12,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141291
  decide +kernel

theorem step175991 : Forces 14 118 16 [1,3,10,0,6,11,8,0,9,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175992 : Forces 14 118 16 [1,3,10,15,6,11,8,0,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step182146 : Forces 14 118 17 [1,3,10,0,6,11,8,15,9,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182147 : Forces 14 118 17 [1,3,10,16,6,11,8,15,9,12,0,5,2] [] Required := by
  refine collision 0 5 7 10 36 ?_
  decide +kernel

theorem step182148 : Forces 14 118 17 [1,3,10,0,6,11,8,15,9,12,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step175993 : Forces 14 118 16 [1,3,10,0,6,11,8,15,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step182146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182149 : Forces 14 118 17 [1,3,10,0,6,11,8,0,9,12,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182150 : Forces 14 118 17 [1,3,10,16,6,11,8,0,9,12,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182151 : Forces 14 118 17 [1,3,10,0,6,11,8,16,9,12,15,5,2] [] Required := by
  refine collision 4 8 8 12 41 ?_
  decide +kernel

theorem step175994 : Forces 14 118 16 [1,3,10,0,6,11,8,0,9,12,15,5,2] [] Required := by
  refine splitGap ?_ step182149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165566 : Forces 14 118 15 [1,3,10,0,6,11,8,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step175991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175993⟩, True.intro⟩, True.intro⟩, step175994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141292 : Forces 14 118 14 [1,3,10,0,6,11,8,0,9,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165566
  decide +kernel

theorem step100717 : Forces 14 118 13 [1,3,10,0,6,11,8,0,9,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141292
  decide +kernel

theorem step100718 : Forces 14 118 13 [1,3,10,0,6,11,8,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58730 : Forces 14 118 12 [1,3,10,0,6,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100716⟩, True.intro⟩, step100717⟩, step100718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100719 : Forces 14 118 13 [1,3,10,0,6,0,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step100720 : Forces 14 118 13 [1,3,10,12,6,0,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step100721 : Forces 14 118 13 [1,3,10,0,6,12,8,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step175995 : Forces 14 118 16 [1,3,10,0,6,0,8,11,9,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step175996 : Forces 14 118 16 [1,3,10,15,6,0,8,11,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step175997 : Forces 14 118 16 [1,3,10,0,6,15,8,11,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step175998 : Forces 14 118 16 [1,3,10,0,6,0,8,11,9,12,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165567 : Forces 14 118 15 [1,3,10,0,6,0,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step175995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175996⟩, True.intro⟩, step175997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141293 : Forces 14 118 14 [1,3,10,0,6,0,8,11,9,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165567
  decide +kernel

theorem step100722 : Forces 14 118 13 [1,3,10,0,6,0,8,11,9,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141293
  decide +kernel

theorem step100723 : Forces 14 118 13 [1,3,10,0,6,0,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58731 : Forces 14 118 12 [1,3,10,0,6,0,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100720⟩, True.intro⟩, step100721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100722⟩, step100723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100724 : Forces 14 118 13 [1,3,10,0,6,0,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step100725 : Forces 14 118 13 [1,3,10,12,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step100726 : Forces 14 118 13 [1,3,10,0,6,12,8,0,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100727 : Forces 14 118 13 [1,3,10,0,6,0,8,12,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step100728 : Forces 14 118 13 [1,3,10,0,6,0,8,0,9,11,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step58732 : Forces 14 118 12 [1,3,10,0,6,0,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step100724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100725⟩, True.intro⟩, step100726⟩, True.intro⟩, step100727⟩, True.intro⟩, True.intro⟩, step100728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58733 : Forces 14 118 12 [1,3,10,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step31799 : Forces 14 118 11 [1,3,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58729⟩, True.intro⟩, step58730⟩, True.intro⟩, step58731⟩, True.intro⟩, step58732⟩, step58733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58734 : Forces 14 118 12 [1,3,0,10,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58735 : Forces 14 118 12 [1,3,11,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step100729 : Forces 14 118 13 [1,3,0,10,6,11,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step100730 : Forces 14 118 13 [1,3,12,10,6,11,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step100731 : Forces 14 118 13 [1,3,0,10,6,11,8,12,9,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step100732 : Forces 14 118 13 [1,3,0,10,6,11,8,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step100733 : Forces 14 118 13 [1,3,0,10,6,11,8,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58736 : Forces 14 118 12 [1,3,0,10,6,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100731⟩, True.intro⟩, step100732⟩, step100733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100734 : Forces 14 118 13 [1,3,0,10,6,0,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100735 : Forces 14 118 13 [1,3,12,10,6,0,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step100736 : Forces 14 118 13 [1,3,0,10,6,12,8,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step100737 : Forces 14 118 13 [1,3,0,10,6,0,8,11,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step100738 : Forces 14 118 13 [1,3,0,10,6,0,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58737 : Forces 14 118 12 [1,3,0,10,6,0,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100735⟩, True.intro⟩, True.intro⟩, step100736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100737⟩, step100738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58738 : Forces 14 118 12 [1,3,0,10,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step58739 : Forces 14 118 12 [1,3,0,10,6,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31800 : Forces 14 118 11 [1,3,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58735⟩, True.intro⟩, True.intro⟩, step58736⟩, True.intro⟩, step58737⟩, True.intro⟩, step58738⟩, step58739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58740 : Forces 14 118 12 [1,3,0,0,6,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step100739 : Forces 14 118 13 [1,3,11,0,6,10,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step100740 : Forces 14 118 13 [1,3,11,12,6,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141294 : Forces 14 118 14 [1,3,11,0,6,10,8,12,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141295 : Forces 14 118 14 [1,3,11,13,6,10,8,12,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step185449 : Forces 14 118 18 [1,3,11,0,6,10,8,12,9,13,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185450 : Forces 14 118 18 [1,3,11,17,6,10,8,12,9,13,0,5,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step185451 : Forces 14 118 18 [1,3,11,0,6,10,8,12,9,13,17,5,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step182152 : Forces 14 118 17 [1,3,11,0,6,10,8,12,9,13,0,5,2] [] Required := by
  refine splitGap ?_ step185449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175999 : Forces 14 118 16 [1,3,11,0,6,10,8,12,9,13,0,5,2] [] Required := by
  refine advance 4 6 ?_ step182152
  decide +kernel

theorem step165568 : Forces 14 118 15 [1,3,11,0,6,10,8,12,9,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step175999
  decide +kernel

theorem step141296 : Forces 14 118 14 [1,3,11,0,6,10,8,12,9,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165568
  decide +kernel

theorem step141297 : Forces 14 118 14 [1,3,11,0,6,10,8,12,9,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100741 : Forces 14 118 13 [1,3,11,0,6,10,8,12,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step141294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141296⟩, step141297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141298 : Forces 14 118 14 [1,3,11,0,6,10,8,0,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141299 : Forces 14 118 14 [1,3,11,13,6,10,8,0,9,12,0,5,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step141300 : Forces 14 118 14 [1,3,11,0,6,10,8,13,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141301 : Forces 14 118 14 [1,3,11,0,6,10,8,0,9,12,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100742 : Forces 14 118 13 [1,3,11,0,6,10,8,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step141298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141300⟩, True.intro⟩, True.intro⟩, step141301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100743 : Forces 14 118 13 [1,3,11,0,6,10,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step58741 : Forces 14 118 12 [1,3,11,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100741⟩, True.intro⟩, step100742⟩, step100743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100744 : Forces 14 118 13 [1,3,0,11,6,10,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step100745 : Forces 14 118 13 [1,3,12,11,6,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100746 : Forces 14 118 13 [1,3,0,11,6,10,8,12,9,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step100747 : Forces 14 118 13 [1,3,0,11,6,10,8,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step100748 : Forces 14 118 13 [1,3,0,11,6,10,8,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58742 : Forces 14 118 12 [1,3,0,11,6,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100746⟩, True.intro⟩, step100747⟩, step100748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100749 : Forces 14 118 13 [1,3,0,0,6,10,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100750 : Forces 14 118 13 [1,3,12,0,6,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100751 : Forces 14 118 13 [1,3,0,12,6,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step141302 : Forces 14 118 14 [1,3,0,0,6,10,8,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141303 : Forces 14 118 14 [1,3,13,0,6,10,8,11,9,12,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step141304 : Forces 14 118 14 [1,3,0,13,6,10,8,11,9,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141305 : Forces 14 118 14 [1,3,0,0,6,10,8,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100752 : Forces 14 118 13 [1,3,0,0,6,10,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step141302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141303⟩, step141304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100753 : Forces 14 118 13 [1,3,0,0,6,10,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58743 : Forces 14 118 12 [1,3,0,0,6,10,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100750⟩, step100751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100752⟩, step100753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100754 : Forces 14 118 13 [1,3,0,0,6,10,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step100755 : Forces 14 118 13 [1,3,12,0,6,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100756 : Forces 14 118 13 [1,3,0,12,6,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step100757 : Forces 14 118 13 [1,3,0,0,6,10,8,12,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step141306 : Forces 14 118 14 [1,3,0,0,6,10,8,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step141307 : Forces 14 118 14 [1,3,13,0,6,10,8,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141308 : Forces 14 118 14 [1,3,0,13,6,10,8,0,9,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141309 : Forces 14 118 14 [1,3,0,0,6,10,8,13,9,11,12,5,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step100758 : Forces 14 118 13 [1,3,0,0,6,10,8,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step141306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141307⟩, step141308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58744 : Forces 14 118 12 [1,3,0,0,6,10,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step100754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100755⟩, step100756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100757⟩, True.intro⟩, True.intro⟩, step100758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58745 : Forces 14 118 12 [1,3,0,0,6,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31801 : Forces 14 118 11 [1,3,0,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58741⟩, step58742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58743⟩, True.intro⟩, step58744⟩, step58745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58746 : Forces 14 118 12 [1,3,0,0,6,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step100759 : Forces 14 118 13 [1,3,11,0,6,0,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step100760 : Forces 14 118 13 [1,3,11,12,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step100761 : Forces 14 118 13 [1,3,11,0,6,12,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141310 : Forces 14 118 14 [1,3,11,0,6,0,8,10,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141311 : Forces 14 118 14 [1,3,11,13,6,0,8,10,9,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141312 : Forces 14 118 14 [1,3,11,0,6,13,8,10,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141313 : Forces 14 118 14 [1,3,11,0,6,0,8,10,9,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step100762 : Forces 14 118 13 [1,3,11,0,6,0,8,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step141310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141311⟩, True.intro⟩, step141312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100763 : Forces 14 118 13 [1,3,11,0,6,0,8,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58747 : Forces 14 118 12 [1,3,11,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100760⟩, True.intro⟩, step100761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100762⟩, step100763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100764 : Forces 14 118 13 [1,3,0,11,6,0,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100765 : Forces 14 118 13 [1,3,12,11,6,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step100766 : Forces 14 118 13 [1,3,0,11,6,12,8,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step100767 : Forces 14 118 13 [1,3,0,11,6,0,8,10,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step100768 : Forces 14 118 13 [1,3,0,11,6,0,8,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58748 : Forces 14 118 12 [1,3,0,11,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100765⟩, True.intro⟩, True.intro⟩, step100766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100767⟩, step100768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58749 : Forces 14 118 12 [1,3,0,0,6,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step100769 : Forces 14 118 13 [1,3,0,0,6,0,8,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141314 : Forces 14 118 14 [1,3,12,0,6,0,8,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141315 : Forces 14 118 14 [1,3,12,13,6,0,8,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141316 : Forces 14 118 14 [1,3,12,0,6,13,8,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141317 : Forces 14 118 14 [1,3,12,0,6,0,8,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step100770 : Forces 14 118 13 [1,3,12,0,6,0,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step141314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141315⟩, True.intro⟩, step141316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100771 : Forces 14 118 13 [1,3,0,12,6,0,8,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step100772 : Forces 14 118 13 [1,3,0,0,6,12,8,10,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100773 : Forces 14 118 13 [1,3,0,0,6,0,8,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58750 : Forces 14 118 12 [1,3,0,0,6,0,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step100769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100770⟩, step100771⟩, True.intro⟩, step100772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58751 : Forces 14 118 12 [1,3,0,0,6,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31802 : Forces 14 118 11 [1,3,0,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58747⟩, step58748⟩, True.intro⟩, step58749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58750⟩, step58751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58752 : Forces 14 118 12 [1,3,0,0,6,0,8,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step100774 : Forces 14 118 13 [1,3,11,0,6,0,8,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step100775 : Forces 14 118 13 [1,3,11,12,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd5a86ad25ca41ca9062873103186),(550,p 0x6cd5a86ad25ca41c99062873103186),(31,p 0x366ad435692a520e4c83143188),(168,p 0x366ad431692a4a0e4473143188),(321,p 0x1b356a2a4a0e4473143188),(107,p 0xd9ab515210722398a),(31,p 0x8420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step141318 : Forces 14 118 14 [1,3,11,0,6,12,8,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141319 : Forces 14 118 14 [1,3,11,13,6,12,8,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step182153 : Forces 14 118 17 [1,3,11,0,6,12,8,13,9,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182154 : Forces 14 118 17 [1,3,11,16,6,12,8,13,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step182155 : Forces 14 118 17 [1,3,11,0,6,12,8,13,9,10,16,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step176000 : Forces 14 118 16 [1,3,11,0,6,12,8,13,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step182153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165569 : Forces 14 118 15 [1,3,11,0,6,12,8,13,9,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176000
  decide +kernel

theorem step141320 : Forces 14 118 14 [1,3,11,0,6,12,8,13,9,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165569
  decide +kernel

theorem step141321 : Forces 14 118 14 [1,3,11,0,6,12,8,0,9,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100776 : Forces 14 118 13 [1,3,11,0,6,12,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step141318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141320⟩, True.intro⟩, True.intro⟩, step141321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141322 : Forces 14 118 14 [1,3,11,0,6,0,8,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141323 : Forces 14 118 14 [1,3,11,13,6,0,8,12,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141324 : Forces 14 118 14 [1,3,11,0,6,13,8,12,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step141325 : Forces 14 118 14 [1,3,11,0,6,0,8,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100777 : Forces 14 118 13 [1,3,11,0,6,0,8,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step141322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141323⟩, True.intro⟩, step141324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100778 : Forces 14 118 13 [1,3,11,0,6,0,8,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58753 : Forces 14 118 12 [1,3,11,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step100774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100775⟩, True.intro⟩, step100776⟩, True.intro⟩, step100777⟩, True.intro⟩, True.intro⟩, step100778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58754 : Forces 14 118 12 [1,3,0,11,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step58755 : Forces 14 118 12 [1,3,0,0,6,11,8,0,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step58756 : Forces 14 118 12 [1,3,0,0,6,0,8,11,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step100779 : Forces 14 118 13 [1,3,0,0,6,0,8,0,9,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step100780 : Forces 14 118 13 [1,3,12,0,6,0,8,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100781 : Forces 14 118 13 [1,3,0,12,6,0,8,0,9,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100782 : Forces 14 118 13 [1,3,0,0,6,12,8,0,9,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step100783 : Forces 14 118 13 [1,3,0,0,6,0,8,12,9,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58757 : Forces 14 118 12 [1,3,0,0,6,0,8,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step100779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100780⟩, step100781⟩, True.intro⟩, step100782⟩, True.intro⟩, step100783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31803 : Forces 14 118 11 [1,3,0,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step58752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58753⟩, step58754⟩, True.intro⟩, step58755⟩, True.intro⟩, step58756⟩, True.intro⟩, True.intro⟩, step58757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58758 : Forces 14 118 12 [1,3,0,0,6,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step58759 : Forces 14 118 12 [1,3,11,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58760 : Forces 14 118 12 [1,3,0,11,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step58761 : Forces 14 118 12 [1,3,0,0,6,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step100784 : Forces 14 118 13 [1,3,0,0,6,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step100785 : Forces 14 118 13 [1,3,12,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step141326 : Forces 14 118 14 [1,3,0,12,6,0,8,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141327 : Forces 14 118 14 [1,3,13,12,6,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step141328 : Forces 14 118 14 [1,3,0,12,6,13,8,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step141329 : Forces 14 118 14 [1,3,0,12,6,0,8,11,9,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step100786 : Forces 14 118 13 [1,3,0,12,6,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step141326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141327⟩, True.intro⟩, True.intro⟩, step141328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100787 : Forces 14 118 13 [1,3,0,0,6,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step100788 : Forces 14 118 13 [1,3,0,0,6,0,8,11,9,12,10,5,2] [] Required := by
  refine priced 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step58762 : Forces 14 118 12 [1,3,0,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step100784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100785⟩, step100786⟩, True.intro⟩, step100787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100789 : Forces 14 118 13 [1,3,0,0,6,0,8,0,9,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step100790 : Forces 14 118 13 [1,3,12,0,6,0,8,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step100791 : Forces 14 118 13 [1,3,0,12,6,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step100792 : Forces 14 118 13 [1,3,0,0,6,12,8,0,9,11,10,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step100793 : Forces 14 118 13 [1,3,0,0,6,0,8,12,9,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58763 : Forces 14 118 12 [1,3,0,0,6,0,8,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step100789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100790⟩, step100791⟩, True.intro⟩, step100792⟩, True.intro⟩, step100793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31804 : Forces 14 118 11 [1,3,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step58758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58759⟩, step58760⟩, True.intro⟩, step58761⟩, True.intro⟩, step58762⟩, True.intro⟩, step58763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17333 : Forces 14 118 10 [1,3,0,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31799⟩, step31800⟩, True.intro⟩, step31801⟩, True.intro⟩, step31802⟩, True.intro⟩, step31803⟩, step31804⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
