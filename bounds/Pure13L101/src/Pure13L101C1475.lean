import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40740 : Forces 13 101 9 [1,4,7,0,6,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step40741 : Forces 13 101 9 [1,4,7,8,6,0,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step84585 : Forces 13 101 10 [1,4,7,0,6,8,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step84586 : Forces 13 101 10 [1,4,7,9,6,8,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step145645 : Forces 13 101 11 [1,4,7,0,6,8,9,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step145646 : Forces 13 101 11 [1,4,7,10,6,8,9,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387004 : Forces 13 101 14 [1,4,7,0,6,8,9,10,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387005 : Forces 13 101 14 [1,4,7,13,6,8,9,10,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387006 : Forces 13 101 14 [1,4,7,0,6,8,9,10,13,3,0,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step387007 : Forces 13 101 14 [1,4,7,0,6,8,9,10,0,3,13,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step318014 : Forces 13 101 13 [1,4,7,0,6,8,9,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step387004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387006⟩, True.intro⟩, step387007⟩, True.intro⟩
  decide +kernel

theorem step224539 : Forces 13 101 12 [1,4,7,0,6,8,9,10,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318014
  decide +kernel

theorem step145647 : Forces 13 101 11 [1,4,7,0,6,8,9,10,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224539
  decide +kernel

theorem step145648 : Forces 13 101 11 [1,4,7,0,6,8,9,0,10,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a18b499290714830941478e41862083102),(2,p 0xc98b5084202108),(1,p 0x4210)] ?_
  decide +kernel

theorem step145649 : Forces 13 101 11 [1,4,7,0,6,8,9,0,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84587 : Forces 13 101 10 [1,4,7,0,6,8,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145647⟩, step145648⟩, True.intro⟩, step145649⟩, True.intro⟩
  decide +kernel

theorem step145650 : Forces 13 101 11 [1,4,7,0,6,8,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step145651 : Forces 13 101 11 [1,4,7,10,6,8,0,9,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step387008 : Forces 13 101 14 [1,4,7,0,6,8,10,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387009 : Forces 13 101 14 [1,4,7,13,6,8,10,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387010 : Forces 13 101 14 [1,4,7,0,6,8,10,9,13,3,0,2] [] Required := by
  refine priced 5001 [(341,p 0x19316a18b48c5a078c41862083102),(568,p 0x64c5a82108)] ?_
  decide +kernel

theorem step387011 : Forces 13 101 14 [1,4,7,0,6,8,10,9,0,3,13,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step318015 : Forces 13 101 13 [1,4,7,0,6,8,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step387008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387010⟩, True.intro⟩, step387011⟩, True.intro⟩
  decide +kernel

theorem step224540 : Forces 13 101 12 [1,4,7,0,6,8,10,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318015
  decide +kernel

theorem step145652 : Forces 13 101 11 [1,4,7,0,6,8,10,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224540
  decide +kernel

theorem step145653 : Forces 13 101 11 [1,4,7,0,6,8,0,9,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step145654 : Forces 13 101 11 [1,4,7,0,6,8,0,9,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84588 : Forces 13 101 10 [1,4,7,0,6,8,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145651⟩, True.intro⟩, True.intro⟩, step145652⟩, True.intro⟩, step145653⟩, True.intro⟩, step145654⟩, True.intro⟩
  decide +kernel

theorem step84589 : Forces 13 101 10 [1,4,7,0,6,8,0,0,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84590 : Forces 13 101 10 [1,4,7,0,6,8,0,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40742 : Forces 13 101 9 [1,4,7,0,6,8,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84586⟩, True.intro⟩, True.intro⟩, step84587⟩, step84588⟩, step84589⟩, True.intro⟩, step84590⟩, True.intro⟩
  decide +kernel

theorem step84591 : Forces 13 101 10 [1,4,7,0,6,0,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step84592 : Forces 13 101 10 [1,4,7,9,6,0,8,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step145655 : Forces 13 101 11 [1,4,7,0,6,9,8,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step145656 : Forces 13 101 11 [1,4,7,10,6,9,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387012 : Forces 13 101 14 [1,4,7,0,6,9,8,10,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387013 : Forces 13 101 14 [1,4,7,13,6,9,8,10,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step387014 : Forces 13 101 14 [1,4,7,0,6,9,8,10,13,3,0,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step387015 : Forces 13 101 14 [1,4,7,0,6,9,8,10,0,3,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step318016 : Forces 13 101 13 [1,4,7,0,6,9,8,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step387012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387014⟩, True.intro⟩, step387015⟩, True.intro⟩
  decide +kernel

theorem step224541 : Forces 13 101 12 [1,4,7,0,6,9,8,10,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318016
  decide +kernel

theorem step145657 : Forces 13 101 11 [1,4,7,0,6,9,8,10,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224541
  decide +kernel

theorem step423736 : Forces 13 101 15 [1,4,7,0,6,9,8,0,10,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step423737 : Forces 13 101 15 [1,4,7,14,6,9,8,0,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step448054 : Forces 13 101 17 [1,4,7,0,6,9,8,14,10,3,0,2] [16] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step448055 : Forces 13 101 17 [1,4,7,16,6,9,8,14,10,3,0,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step448056 : Forces 13 101 17 [1,4,7,0,6,9,8,14,10,3,16,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step440921 : Forces 13 101 16 [1,4,7,0,6,9,8,14,10,3,0,2] [] Required := by
  refine splitGap ?_ step448054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448056⟩, True.intro⟩
  decide +kernel

theorem step423738 : Forces 13 101 15 [1,4,7,0,6,9,8,14,10,3,0,2] [] Required := by
  refine advance 4 6 ?_ step440921
  decide +kernel

theorem step423739 : Forces 13 101 15 [1,4,7,0,6,9,8,0,10,3,14,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387016 : Forces 13 101 14 [1,4,7,0,6,9,8,0,10,3,0,2] [] Required := by
  refine splitGap ?_ step423736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423738⟩, True.intro⟩, True.intro⟩, step423739⟩, True.intro⟩
  decide +kernel

theorem step318017 : Forces 13 101 13 [1,4,7,0,6,9,8,0,10,3,0,2] [] Required := by
  refine advance 8 10 ?_ step387016
  decide +kernel

theorem step224542 : Forces 13 101 12 [1,4,7,0,6,9,8,0,10,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318017
  decide +kernel

theorem step145658 : Forces 13 101 11 [1,4,7,0,6,9,8,0,10,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224542
  decide +kernel

theorem step145659 : Forces 13 101 11 [1,4,7,0,6,9,8,0,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84593 : Forces 13 101 10 [1,4,7,0,6,9,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145657⟩, step145658⟩, True.intro⟩, step145659⟩, True.intro⟩
  decide +kernel

theorem step145660 : Forces 13 101 11 [1,4,7,0,6,0,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step145661 : Forces 13 101 11 [1,4,7,10,6,0,8,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387017 : Forces 13 101 14 [1,4,7,0,6,10,8,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387018 : Forces 13 101 14 [1,4,7,13,6,10,8,9,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step387019 : Forces 13 101 14 [1,4,7,0,6,10,8,9,13,3,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step387020 : Forces 13 101 14 [1,4,7,0,6,10,8,9,0,3,13,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step318018 : Forces 13 101 13 [1,4,7,0,6,10,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step387017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387019⟩, True.intro⟩, step387020⟩, True.intro⟩
  decide +kernel

theorem step224543 : Forces 13 101 12 [1,4,7,0,6,10,8,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318018
  decide +kernel

theorem step145662 : Forces 13 101 11 [1,4,7,0,6,10,8,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224543
  decide +kernel

theorem step145663 : Forces 13 101 11 [1,4,7,0,6,0,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step145664 : Forces 13 101 11 [1,4,7,0,6,0,8,9,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84594 : Forces 13 101 10 [1,4,7,0,6,0,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145661⟩, True.intro⟩, step145662⟩, True.intro⟩, True.intro⟩, step145663⟩, True.intro⟩, step145664⟩, True.intro⟩
  decide +kernel

theorem step84595 : Forces 13 101 10 [1,4,7,0,6,0,8,0,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84596 : Forces 13 101 10 [1,4,7,0,6,0,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40743 : Forces 13 101 9 [1,4,7,0,6,0,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84592⟩, True.intro⟩, step84593⟩, True.intro⟩, step84594⟩, step84595⟩, True.intro⟩, step84596⟩, True.intro⟩
  decide +kernel

theorem step84597 : Forces 13 101 10 [1,4,7,0,6,0,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step84598 : Forces 13 101 10 [1,4,7,9,6,0,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step145665 : Forces 13 101 11 [1,4,7,0,6,9,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step145666 : Forces 13 101 11 [1,4,7,10,6,9,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step387021 : Forces 13 101 14 [1,4,7,0,6,9,10,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387022 : Forces 13 101 14 [1,4,7,13,6,9,10,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step387023 : Forces 13 101 14 [1,4,7,0,6,9,10,8,13,3,0,2] [] Required := by
  refine priced 5001 [(341,p 0x19316a18b48c5a078c41862083102),(568,p 0x64c5a82108)] ?_
  decide +kernel

theorem step387024 : Forces 13 101 14 [1,4,7,0,6,9,10,8,0,3,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step318019 : Forces 13 101 13 [1,4,7,0,6,9,10,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step387021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387023⟩, True.intro⟩, step387024⟩, True.intro⟩
  decide +kernel

theorem step224544 : Forces 13 101 12 [1,4,7,0,6,9,10,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318019
  decide +kernel

theorem step145667 : Forces 13 101 11 [1,4,7,0,6,9,10,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224544
  decide +kernel

theorem step145668 : Forces 13 101 11 [1,4,7,0,6,9,0,8,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step145669 : Forces 13 101 11 [1,4,7,0,6,9,0,8,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84599 : Forces 13 101 10 [1,4,7,0,6,9,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145666⟩, True.intro⟩, True.intro⟩, step145667⟩, True.intro⟩, step145668⟩, True.intro⟩, step145669⟩, True.intro⟩
  decide +kernel

theorem step145670 : Forces 13 101 11 [1,4,7,0,6,0,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step145671 : Forces 13 101 11 [1,4,7,10,6,0,9,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387025 : Forces 13 101 14 [1,4,7,0,6,10,9,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387026 : Forces 13 101 14 [1,4,7,13,6,10,9,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step387027 : Forces 13 101 14 [1,4,7,0,6,10,9,8,13,3,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step387028 : Forces 13 101 14 [1,4,7,0,6,10,9,8,0,3,13,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step318020 : Forces 13 101 13 [1,4,7,0,6,10,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step387025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387027⟩, True.intro⟩, step387028⟩, True.intro⟩
  decide +kernel

theorem step224545 : Forces 13 101 12 [1,4,7,0,6,10,9,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318020
  decide +kernel

theorem step145672 : Forces 13 101 11 [1,4,7,0,6,10,9,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224545
  decide +kernel

theorem step145673 : Forces 13 101 11 [1,4,7,0,6,0,9,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step145674 : Forces 13 101 11 [1,4,7,0,6,0,9,8,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84600 : Forces 13 101 10 [1,4,7,0,6,0,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145671⟩, True.intro⟩, step145672⟩, True.intro⟩, True.intro⟩, step145673⟩, True.intro⟩, step145674⟩, True.intro⟩
  decide +kernel

theorem step84601 : Forces 13 101 10 [1,4,7,0,6,0,0,8,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84602 : Forces 13 101 10 [1,4,7,0,6,0,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40744 : Forces 13 101 9 [1,4,7,0,6,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84598⟩, True.intro⟩, step84599⟩, step84600⟩, True.intro⟩, step84601⟩, True.intro⟩, step84602⟩, True.intro⟩
  decide +kernel

theorem step40745 : Forces 13 101 9 [1,4,7,0,6,0,0,0,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step40746 : Forces 13 101 9 [1,4,7,0,6,0,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18379 : Forces 13 101 8 [1,4,7,0,6,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40741⟩, True.intro⟩, step40742⟩, step40743⟩, step40744⟩, step40745⟩, True.intro⟩, step40746⟩, True.intro⟩
  decide +kernel

theorem step40747 : Forces 13 101 9 [1,4,0,7,6,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step40748 : Forces 13 101 9 [1,4,8,7,6,0,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step84603 : Forces 13 101 10 [1,4,0,7,6,8,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step84604 : Forces 13 101 10 [1,4,9,7,6,8,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step145675 : Forces 13 101 11 [1,4,0,7,6,8,9,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145676 : Forces 13 101 11 [1,4,10,7,6,8,9,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step224546 : Forces 13 101 12 [1,4,0,7,6,8,9,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224547 : Forces 13 101 12 [1,4,11,7,6,8,9,10,0,3,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step224548 : Forces 13 101 12 [1,4,0,7,6,8,9,10,11,3,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step224549 : Forces 13 101 12 [1,4,0,7,6,8,9,10,0,3,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step145677 : Forces 13 101 11 [1,4,0,7,6,8,9,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224548⟩, True.intro⟩, step224549⟩, True.intro⟩
  decide +kernel

theorem step145678 : Forces 13 101 11 [1,4,0,7,6,8,9,0,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145679 : Forces 13 101 11 [1,4,0,7,6,8,9,0,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84605 : Forces 13 101 10 [1,4,0,7,6,8,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145677⟩, step145678⟩, True.intro⟩, step145679⟩, True.intro⟩
  decide +kernel

theorem step145680 : Forces 13 101 11 [1,4,0,7,6,8,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145681 : Forces 13 101 11 [1,4,10,7,6,8,0,9,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step224550 : Forces 13 101 12 [1,4,0,7,6,8,10,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224551 : Forces 13 101 12 [1,4,11,7,6,8,10,9,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step224552 : Forces 13 101 12 [1,4,0,7,6,8,10,9,11,3,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step224553 : Forces 13 101 12 [1,4,0,7,6,8,10,9,0,3,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step145682 : Forces 13 101 11 [1,4,0,7,6,8,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224552⟩, True.intro⟩, step224553⟩, True.intro⟩
  decide +kernel

theorem step145683 : Forces 13 101 11 [1,4,0,7,6,8,0,9,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145684 : Forces 13 101 11 [1,4,0,7,6,8,0,9,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84606 : Forces 13 101 10 [1,4,0,7,6,8,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145682⟩, True.intro⟩, step145683⟩, True.intro⟩, step145684⟩, True.intro⟩
  decide +kernel

theorem step84607 : Forces 13 101 10 [1,4,0,7,6,8,0,0,9,3,0,2] [] Required := by
  refine priced 10002 [(529,p 0x3262d4316932a92730839439c834518828c2),(529,p 0x3262d431692a990730739439c82c418820c2),(144,p 0x19316a18b49544739839ca2c418820c2),(433,p 0x19316a2239ce)] ?_
  decide +kernel

theorem step84608 : Forces 13 101 10 [1,4,0,7,6,8,0,0,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40749 : Forces 13 101 9 [1,4,0,7,6,8,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84605⟩, step84606⟩, step84607⟩, True.intro⟩, step84608⟩, True.intro⟩
  decide +kernel

theorem step84609 : Forces 13 101 10 [1,4,0,7,6,0,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step84610 : Forces 13 101 10 [1,4,9,7,6,0,8,0,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step145685 : Forces 13 101 11 [1,4,0,7,6,9,8,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145686 : Forces 13 101 11 [1,4,10,7,6,9,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step224554 : Forces 13 101 12 [1,4,0,7,6,9,8,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224555 : Forces 13 101 12 [1,4,11,7,6,9,8,10,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step224556 : Forces 13 101 12 [1,4,0,7,6,9,8,10,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step224557 : Forces 13 101 12 [1,4,0,7,6,9,8,10,0,3,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step145687 : Forces 13 101 11 [1,4,0,7,6,9,8,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224556⟩, True.intro⟩, step224557⟩, True.intro⟩
  decide +kernel

theorem step145688 : Forces 13 101 11 [1,4,0,7,6,9,8,0,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145689 : Forces 13 101 11 [1,4,0,7,6,9,8,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84611 : Forces 13 101 10 [1,4,0,7,6,9,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145687⟩, step145688⟩, True.intro⟩, step145689⟩, True.intro⟩
  decide +kernel

theorem step145690 : Forces 13 101 11 [1,4,0,7,6,0,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145691 : Forces 13 101 11 [1,4,10,7,6,0,8,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step224558 : Forces 13 101 12 [1,4,0,7,6,10,8,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224559 : Forces 13 101 12 [1,4,11,7,6,10,8,9,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step224560 : Forces 13 101 12 [1,4,0,7,6,10,8,9,11,3,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step224561 : Forces 13 101 12 [1,4,0,7,6,10,8,9,0,3,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step145692 : Forces 13 101 11 [1,4,0,7,6,10,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224560⟩, True.intro⟩, step224561⟩, True.intro⟩
  decide +kernel

theorem step145693 : Forces 13 101 11 [1,4,0,7,6,0,8,9,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145694 : Forces 13 101 11 [1,4,0,7,6,0,8,9,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84612 : Forces 13 101 10 [1,4,0,7,6,0,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145691⟩, True.intro⟩, True.intro⟩, step145692⟩, True.intro⟩, True.intro⟩, step145693⟩, True.intro⟩, step145694⟩, True.intro⟩
  decide +kernel

theorem step84613 : Forces 13 101 10 [1,4,0,7,6,0,8,0,9,3,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d431692a520e44731439882c518828c2),(1137,p 0x3262d431692a520e44731439882c418820c2),(454,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step145695 : Forces 13 101 11 [1,4,0,7,6,0,8,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step145696 : Forces 13 101 11 [1,4,10,7,6,0,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step145697 : Forces 13 101 11 [1,4,0,7,6,10,8,0,0,3,9,2] [] Required := by
  refine priced 8 [(1,p 0x1954841c420c2c418820c2),(1,p 0x54842018c6),(2,p 0x4210)] ?_
  decide +kernel

theorem step440922 : Forces 13 101 16 [1,4,0,7,6,0,8,10,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step440923 : Forces 13 101 16 [1,4,15,7,6,0,8,10,0,3,9,2] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step448057 : Forces 13 101 17 [1,4,0,7,6,15,8,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448058 : Forces 13 101 17 [1,4,16,7,6,15,8,10,0,3,9,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step448059 : Forces 13 101 17 [1,4,0,7,6,15,8,10,16,3,9,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step440924 : Forces 13 101 16 [1,4,0,7,6,15,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step448057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440925 : Forces 13 101 16 [1,4,0,7,6,0,8,10,15,3,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423740 : Forces 13 101 15 [1,4,0,7,6,0,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step440922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440923⟩, True.intro⟩, True.intro⟩, step440924⟩, True.intro⟩, True.intro⟩, step440925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387029 : Forces 13 101 14 [1,4,0,7,6,0,8,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423740
  decide +kernel

theorem step318021 : Forces 13 101 13 [1,4,0,7,6,0,8,10,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step387029
  decide +kernel

theorem step224562 : Forces 13 101 12 [1,4,0,7,6,0,8,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318021
  decide +kernel

theorem step145698 : Forces 13 101 11 [1,4,0,7,6,0,8,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224562
  decide +kernel

theorem step145699 : Forces 13 101 11 [1,4,0,7,6,0,8,0,10,3,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step84614 : Forces 13 101 10 [1,4,0,7,6,0,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step145695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145696⟩, True.intro⟩, True.intro⟩, step145697⟩, True.intro⟩, step145698⟩, step145699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40750 : Forces 13 101 9 [1,4,0,7,6,0,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84610⟩, True.intro⟩, True.intro⟩, step84611⟩, True.intro⟩, step84612⟩, step84613⟩, True.intro⟩, step84614⟩, True.intro⟩
  decide +kernel

theorem step84615 : Forces 13 101 10 [1,4,0,7,6,0,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step84616 : Forces 13 101 10 [1,4,9,7,6,0,0,8,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step145700 : Forces 13 101 11 [1,4,0,7,6,9,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145701 : Forces 13 101 11 [1,4,10,7,6,9,0,8,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step145702 : Forces 13 101 11 [1,4,0,7,6,9,10,8,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e34518828c2)] ?_
  decide +kernel

theorem step145703 : Forces 13 101 11 [1,4,0,7,6,9,0,8,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145704 : Forces 13 101 11 [1,4,0,7,6,9,0,8,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84617 : Forces 13 101 10 [1,4,0,7,6,9,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145702⟩, True.intro⟩, step145703⟩, True.intro⟩, step145704⟩, True.intro⟩
  decide +kernel

theorem step145705 : Forces 13 101 11 [1,4,0,7,6,0,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145706 : Forces 13 101 11 [1,4,10,7,6,0,9,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step145707 : Forces 13 101 11 [1,4,0,7,6,10,9,8,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e34518828c2)] ?_
  decide +kernel

theorem step145708 : Forces 13 101 11 [1,4,0,7,6,0,9,8,10,3,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step145709 : Forces 13 101 11 [1,4,0,7,6,0,9,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step84618 : Forces 13 101 10 [1,4,0,7,6,0,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145706⟩, True.intro⟩, True.intro⟩, step145707⟩, True.intro⟩, True.intro⟩, step145708⟩, True.intro⟩, step145709⟩, True.intro⟩
  decide +kernel

theorem step84619 : Forces 13 101 10 [1,4,0,7,6,0,0,8,9,3,0,2] [] Required := by
  refine priced 9998 [(1034,p 0x3262d4316918b41544831439882c518828c2),(173,p 0x19316a18b4913c6314318824318818c2),(172,p 0x64c5a879a318a)] ?_
  decide +kernel

theorem step145710 : Forces 13 101 11 [1,4,0,7,6,0,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step145711 : Forces 13 101 11 [1,4,10,7,6,0,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step440926 : Forces 13 101 16 [1,4,0,7,6,10,0,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440927 : Forces 13 101 16 [1,4,15,7,6,10,0,8,0,3,9,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca)] ?_
  decide +kernel

theorem step440928 : Forces 13 101 16 [1,4,0,7,6,10,15,8,0,3,9,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step440929 : Forces 13 101 16 [1,4,0,7,6,10,0,8,15,3,9,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step423741 : Forces 13 101 15 [1,4,0,7,6,10,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440928⟩, True.intro⟩, step440929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387030 : Forces 13 101 14 [1,4,0,7,6,10,0,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423741
  decide +kernel

theorem step318022 : Forces 13 101 13 [1,4,0,7,6,10,0,8,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step387030
  decide +kernel

theorem step224563 : Forces 13 101 12 [1,4,0,7,6,10,0,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318022
  decide +kernel

theorem step145712 : Forces 13 101 11 [1,4,0,7,6,10,0,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224563
  decide +kernel

theorem step440930 : Forces 13 101 16 [1,4,0,7,6,0,10,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step440931 : Forces 13 101 16 [1,4,15,7,6,0,10,8,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988)] ?_
  decide +kernel

theorem step448060 : Forces 13 101 17 [1,4,0,7,6,15,10,8,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448061 : Forces 13 101 17 [1,4,16,7,6,15,10,8,0,3,9,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step448062 : Forces 13 101 17 [1,4,0,7,6,15,10,8,16,3,9,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step440932 : Forces 13 101 16 [1,4,0,7,6,15,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step448060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440933 : Forces 13 101 16 [1,4,0,7,6,0,10,8,15,3,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423742 : Forces 13 101 15 [1,4,0,7,6,0,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440931⟩, True.intro⟩, True.intro⟩, step440932⟩, True.intro⟩, True.intro⟩, step440933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387031 : Forces 13 101 14 [1,4,0,7,6,0,10,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423742
  decide +kernel

theorem step318023 : Forces 13 101 13 [1,4,0,7,6,0,10,8,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step387031
  decide +kernel

theorem step224564 : Forces 13 101 12 [1,4,0,7,6,0,10,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318023
  decide +kernel

theorem step145713 : Forces 13 101 11 [1,4,0,7,6,0,10,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224564
  decide +kernel

theorem step145714 : Forces 13 101 11 [1,4,0,7,6,0,0,8,10,3,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step84620 : Forces 13 101 10 [1,4,0,7,6,0,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145711⟩, True.intro⟩, True.intro⟩, step145712⟩, step145713⟩, True.intro⟩, step145714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40751 : Forces 13 101 9 [1,4,0,7,6,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84616⟩, True.intro⟩, True.intro⟩, step84617⟩, step84618⟩, True.intro⟩, step84619⟩, True.intro⟩, step84620⟩, True.intro⟩
  decide +kernel

theorem step40752 : Forces 13 101 9 [1,4,0,7,6,0,0,0,8,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d265544731439882c518828c2),(1,p 0x64c5a862d255544731439882c418820c2),(1,p 0x64c5a862d25513c7314318824318818c2)] ?_
  decide +kernel

theorem step40753 : Forces 13 101 9 [1,4,0,7,6,0,0,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step18380 : Forces 13 101 8 [1,4,0,7,6,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40748⟩, True.intro⟩, True.intro⟩, step40749⟩, step40750⟩, step40751⟩, step40752⟩, True.intro⟩, step40753⟩, True.intro⟩
  decide +kernel

theorem step40754 : Forces 13 101 9 [1,4,0,0,6,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step40755 : Forces 13 101 9 [1,4,8,0,6,7,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step84621 : Forces 13 101 10 [1,4,0,8,6,7,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step84622 : Forces 13 101 10 [1,4,9,8,6,7,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step145715 : Forces 13 101 11 [1,4,0,8,6,7,9,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145716 : Forces 13 101 11 [1,4,10,8,6,7,9,0,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step145717 : Forces 13 101 11 [1,4,0,8,6,7,9,10,0,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8c98940a49c4a4c34618830c2),(119,p 0x64c5a8525224318818c2),(953,p 0xc98b50a4a418c6)] ?_
  decide +kernel

theorem step145718 : Forces 13 101 11 [1,4,0,8,6,7,9,0,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145719 : Forces 13 101 11 [1,4,0,8,6,7,9,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step84623 : Forces 13 101 10 [1,4,0,8,6,7,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145717⟩, step145718⟩, True.intro⟩, step145719⟩, True.intro⟩
  decide +kernel

theorem step145720 : Forces 13 101 11 [1,4,0,8,6,7,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145721 : Forces 13 101 11 [1,4,10,8,6,7,0,9,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step224565 : Forces 13 101 12 [1,4,0,8,6,7,10,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224566 : Forces 13 101 12 [1,4,11,8,6,7,10,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step224567 : Forces 13 101 12 [1,4,0,8,6,7,10,9,11,3,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step224568 : Forces 13 101 12 [1,4,0,8,6,7,10,9,0,3,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step145722 : Forces 13 101 11 [1,4,0,8,6,7,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224567⟩, True.intro⟩, step224568⟩, True.intro⟩
  decide +kernel

theorem step145723 : Forces 13 101 11 [1,4,0,8,6,7,0,9,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145724 : Forces 13 101 11 [1,4,0,8,6,7,0,9,0,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step84624 : Forces 13 101 10 [1,4,0,8,6,7,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145722⟩, True.intro⟩, step145723⟩, True.intro⟩, step145724⟩, True.intro⟩
  decide +kernel

theorem step84625 : Forces 13 101 10 [1,4,0,8,6,7,0,0,9,3,0,2] [] Required := by
  refine priced 10000 [(488,p 0x3262d4316932a94730839439c834618830c2),(244,p 0x3262d431692a990730739439c82c418820c2),(609,p 0x19316a18b49544739839ca24318818c2),(244,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step84626 : Forces 13 101 10 [1,4,0,8,6,7,0,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step40756 : Forces 13 101 9 [1,4,0,8,6,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84623⟩, step84624⟩, step84625⟩, True.intro⟩, step84626⟩, True.intro⟩
  decide +kernel

theorem step84627 : Forces 13 101 10 [1,4,0,0,6,7,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step84628 : Forces 13 101 10 [1,4,9,0,6,7,8,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step84629 : Forces 13 101 10 [1,4,0,9,6,7,8,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145725 : Forces 13 101 11 [1,4,0,0,6,7,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step145726 : Forces 13 101 11 [1,4,10,0,6,7,8,9,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step145727 : Forces 13 101 11 [1,4,0,10,6,7,8,9,0,3,0,2] [] Required := by
  refine priced 10006 [(152,p 0xc98b519312818938a498524a3c718838c2),(303,p 0xc98b519312818938a498524a34618830c2),(1363,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step145728 : Forces 13 101 11 [1,4,0,0,6,7,8,9,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145729 : Forces 13 101 11 [1,4,0,0,6,7,8,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84630 : Forces 13 101 10 [1,4,0,0,6,7,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145726⟩, step145727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145728⟩, True.intro⟩, step145729⟩, True.intro⟩
  decide +kernel

theorem step145730 : Forces 13 101 11 [1,4,0,0,6,7,8,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145731 : Forces 13 101 11 [1,4,10,0,6,7,8,0,9,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step224569 : Forces 13 101 12 [1,4,0,10,6,7,8,0,9,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step224570 : Forces 13 101 12 [1,4,11,10,6,7,8,0,9,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224571 : Forces 13 101 12 [1,4,0,10,6,7,8,11,9,3,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step224572 : Forces 13 101 12 [1,4,0,10,6,7,8,0,9,3,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step145732 : Forces 13 101 11 [1,4,0,10,6,7,8,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step224569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224571⟩, True.intro⟩, True.intro⟩, step224572⟩, True.intro⟩
  decide +kernel

theorem step145733 : Forces 13 101 11 [1,4,0,0,6,7,8,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145734 : Forces 13 101 11 [1,4,0,0,6,7,8,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84631 : Forces 13 101 10 [1,4,0,0,6,7,8,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step145730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145731⟩, step145732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145733⟩, True.intro⟩, True.intro⟩, step145734⟩, True.intro⟩
  decide +kernel

theorem step84632 : Forces 13 101 10 [1,4,0,0,6,7,8,0,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0x551210710830d1c318818c2),(1,p 0x1521081218c6)] ?_
  decide +kernel

theorem step40757 : Forces 13 101 9 [1,4,0,0,6,7,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84628⟩, step84629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84630⟩, step84631⟩, True.intro⟩, step84632⟩, True.intro⟩
  decide +kernel

theorem step84633 : Forces 13 101 10 [1,4,0,0,6,7,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step84634 : Forces 13 101 10 [1,4,9,0,6,7,0,8,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step145735 : Forces 13 101 11 [1,4,0,9,6,7,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145736 : Forces 13 101 11 [1,4,10,9,6,7,0,8,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step224573 : Forces 13 101 12 [1,4,0,9,6,7,10,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224574 : Forces 13 101 12 [1,4,11,9,6,7,10,8,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step224575 : Forces 13 101 12 [1,4,0,9,6,7,10,8,11,3,0,2] [] Required := by
  refine collision 3 6 7 10 22 ?_
  decide +kernel

theorem step224576 : Forces 13 101 12 [1,4,0,9,6,7,10,8,0,3,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step145737 : Forces 13 101 11 [1,4,0,9,6,7,10,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224575⟩, True.intro⟩, step224576⟩, True.intro⟩
  decide +kernel

theorem step145738 : Forces 13 101 11 [1,4,0,9,6,7,0,8,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145739 : Forces 13 101 11 [1,4,0,9,6,7,0,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step84635 : Forces 13 101 10 [1,4,0,9,6,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145737⟩, True.intro⟩, step145738⟩, True.intro⟩, step145739⟩, True.intro⟩
  decide +kernel

theorem step145740 : Forces 13 101 11 [1,4,0,0,6,7,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step145741 : Forces 13 101 11 [1,4,10,0,6,7,9,8,0,3,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a326250292714930949488e41862083102),(1072,p 0xc98b5152528162106),(714,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step145742 : Forces 13 101 11 [1,4,0,10,6,7,9,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step145743 : Forces 13 101 11 [1,4,0,0,6,7,9,8,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145744 : Forces 13 101 11 [1,4,0,0,6,7,9,8,0,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step84636 : Forces 13 101 10 [1,4,0,0,6,7,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145741⟩, step145742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145743⟩, True.intro⟩, step145744⟩, True.intro⟩
  decide +kernel

theorem step84637 : Forces 13 101 10 [1,4,0,0,6,7,0,8,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step145745 : Forces 13 101 11 [1,4,0,0,6,7,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step145746 : Forces 13 101 11 [1,4,10,0,6,7,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step440934 : Forces 13 101 16 [1,4,0,10,6,7,0,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step450203 : Forces 13 101 18 [1,4,15,10,6,7,0,8,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450204 : Forces 13 101 18 [1,4,15,10,6,7,17,8,0,3,9,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step450205 : Forces 13 101 18 [1,4,15,10,6,7,0,8,17,3,9,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step448063 : Forces 13 101 17 [1,4,15,10,6,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step450203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450204⟩, True.intro⟩, step450205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440935 : Forces 13 101 16 [1,4,15,10,6,7,0,8,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step448063
  decide +kernel

theorem step440936 : Forces 13 101 16 [1,4,0,10,6,7,15,8,0,3,9,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step440937 : Forces 13 101 16 [1,4,0,10,6,7,0,8,15,3,9,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step423743 : Forces 13 101 15 [1,4,0,10,6,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440936⟩, True.intro⟩, step440937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387032 : Forces 13 101 14 [1,4,0,10,6,7,0,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423743
  decide +kernel

theorem step318024 : Forces 13 101 13 [1,4,0,10,6,7,0,8,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step387032
  decide +kernel

theorem step224577 : Forces 13 101 12 [1,4,0,10,6,7,0,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318024
  decide +kernel

theorem step145747 : Forces 13 101 11 [1,4,0,10,6,7,0,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224577
  decide +kernel

theorem step145748 : Forces 13 101 11 [1,4,0,0,6,7,10,8,0,3,9,2] [] Required := by
  refine priced 10000 [(1111,p 0xb94940d1c318818c2),(2222,p 0x14948b1c318818c2),(2223,p 0x2108)] ?_
  decide +kernel

theorem step145749 : Forces 13 101 11 [1,4,0,0,6,7,0,8,10,3,9,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step84638 : Forces 13 101 10 [1,4,0,0,6,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145746⟩, step145747⟩, True.intro⟩, True.intro⟩, step145748⟩, True.intro⟩, step145749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40758 : Forces 13 101 9 [1,4,0,0,6,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84634⟩, step84635⟩, True.intro⟩, True.intro⟩, step84636⟩, True.intro⟩, step84637⟩, True.intro⟩, step84638⟩, True.intro⟩
  decide +kernel

theorem step84639 : Forces 13 101 10 [1,4,0,0,6,7,0,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step84640 : Forces 13 101 10 [1,4,9,0,6,7,0,0,8,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step84641 : Forces 13 101 10 [1,4,0,9,6,7,0,0,8,3,0,2] [] Required := by
  refine priced 10000 [(488,p 0x3262d4316932a94730839439c834618830c2),(244,p 0x3262d431692a990730739439c82c418820c2),(609,p 0x19316a18b49544739839ca24318818c2),(244,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step145750 : Forces 13 101 11 [1,4,0,0,6,7,9,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145751 : Forces 13 101 11 [1,4,10,0,6,7,9,0,8,3,0,2] [] Required := by
  refine priced 5001 [(341,p 0x19316a18b499290714830941478c41862083102),(568,p 0xc98b5084202108)] ?_
  decide +kernel

theorem step145752 : Forces 13 101 11 [1,4,0,10,6,7,9,0,8,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step145753 : Forces 13 101 11 [1,4,0,0,6,7,9,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145754 : Forces 13 101 11 [1,4,0,0,6,7,9,0,8,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step84642 : Forces 13 101 10 [1,4,0,0,6,7,9,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step145750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145751⟩, step145752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145753⟩, True.intro⟩, True.intro⟩, step145754⟩, True.intro⟩
  decide +kernel

theorem step84643 : Forces 13 101 10 [1,4,0,0,6,7,0,9,8,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step84644 : Forces 13 101 10 [1,4,0,0,6,7,0,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40759 : Forces 13 101 9 [1,4,0,0,6,7,0,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step84639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84640⟩, step84641⟩, True.intro⟩, True.intro⟩, step84642⟩, step84643⟩, True.intro⟩, True.intro⟩, step84644⟩, True.intro⟩
  decide +kernel

theorem step40760 : Forces 13 101 9 [1,4,0,0,6,7,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step18381 : Forces 13 101 8 [1,4,0,0,6,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40755⟩, step40756⟩, True.intro⟩, True.intro⟩, step40757⟩, step40758⟩, step40759⟩, True.intro⟩, step40760⟩, True.intro⟩
  decide +kernel

end Pure13L101
