import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19920 : Forces 13 101 8 [2,1,0,0,0,6,0,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19921 : Forces 13 101 8 [2,1,7,0,0,6,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(588,p 0xcb2c98941524e62268c41862083102),(588,p 0xcb2a92941120e61a48841842082102),(589,p 0xcae99294111ce61a2108),(588,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step44948 : Forces 13 101 9 [2,1,0,7,0,6,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44949 : Forces 13 101 9 [2,1,8,7,0,6,0,5,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step44950 : Forces 13 101 9 [2,1,0,7,8,6,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44951 : Forces 13 101 9 [2,1,0,7,0,6,8,5,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44952 : Forces 13 101 9 [2,1,0,7,0,6,0,5,8,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x659314918a41528e622394834618830c2),(371,p 0x659314918a41324e62239482c518828c2),(370,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step44953 : Forces 13 101 9 [2,1,0,7,0,6,0,5,0,8,0,4] [] Required := by
  refine priced 10002 [(463,p 0x64c5a8c98941728e622414834618830c2),(463,p 0x64c5a8b94941320e61e314824418820c2),(93,p 0x64c5a8b94941120e61e314824418820c2),(92,p 0x64c5a8b94941120e61a314824418820c2),(93,p 0x64c5a8a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step92651 : Forces 13 101 10 [2,1,0,7,0,6,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92652 : Forces 13 101 10 [2,1,9,7,0,6,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92653 : Forces 13 101 10 [2,1,0,7,9,6,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92654 : Forces 13 101 10 [2,1,0,7,0,6,9,5,0,0,8,4] [] Required := by
  refine priced 10000 [(435,p 0x1964c4a05a4e292622414834618828c2),(869,p 0xcaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step92655 : Forces 13 101 10 [2,1,0,7,0,6,0,5,9,0,8,4] [] Required := by
  refine priced 51 [(2,p 0x19314918a41524e622394834618830c2),(1,p 0x19314918a41524e62239482c518828c2),(3,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step155787 : Forces 13 101 11 [2,1,0,7,0,6,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155788 : Forces 13 101 11 [2,1,10,7,0,6,0,5,0,9,8,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step155789 : Forces 13 101 11 [2,1,0,7,10,6,0,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155790 : Forces 13 101 11 [2,1,0,7,0,6,10,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155791 : Forces 13 101 11 [2,1,0,7,0,6,0,5,10,9,8,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step92656 : Forces 13 101 10 [2,1,0,7,0,6,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step155787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155788⟩, True.intro⟩, step155789⟩, True.intro⟩, step155790⟩, True.intro⟩, step155791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44954 : Forces 13 101 9 [2,1,0,7,0,6,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step92651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92652⟩, True.intro⟩, step92653⟩, True.intro⟩, step92654⟩, True.intro⟩, step92655⟩, step92656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19922 : Forces 13 101 8 [2,1,0,7,0,6,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step44948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44949⟩, True.intro⟩, step44950⟩, True.intro⟩, step44951⟩, True.intro⟩, step44952⟩, step44953⟩, step44954⟩, True.intro⟩
  decide +kernel

theorem step44955 : Forces 13 101 9 [2,1,0,0,7,6,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step44956 : Forces 13 101 9 [2,1,8,0,7,6,0,5,0,0,0,4] [] Required := by
  refine priced 9998 [(175,p 0x65964c4a0a94730939478c41862083102),(439,p 0x65964c4a0a94730939468c41862083102),(175,p 0x65964a4a0992730839468c41862083102),(307,p 0xcaa992940739c2108),(44,p 0xc94a50739c2108),(1316,p 0x64a52839ce),(351,p 0x325294)] ?_
  decide +kernel

theorem step44957 : Forces 13 101 9 [2,1,0,8,7,6,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(175,p 0x65964c4a0a94730939441c83c718838c2),(88,p 0x65964c4a0992730839441c834618830c2),(614,p 0x65964c4a0992730839439c82c518828c2),(88,p 0x65964a4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44958 : Forces 13 101 9 [2,1,0,0,7,6,8,5,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step44959 : Forces 13 101 9 [2,1,0,0,7,6,0,5,8,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step92657 : Forces 13 101 10 [2,1,0,0,7,6,0,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92658 : Forces 13 101 10 [2,1,9,0,7,6,0,5,0,8,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step92659 : Forces 13 101 10 [2,1,0,9,7,6,0,5,0,8,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92660 : Forces 13 101 10 [2,1,0,0,7,6,9,5,0,8,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92661 : Forces 13 101 10 [2,1,0,0,7,6,0,5,9,8,0,4] [] Required := by
  refine priced 42 [(3,p 0x3262d4316918b41728e612728f34618830c2),(1,p 0x64c5a888e730b1c318818c2),(1,p 0xc96b5091c318818c2)] ?_
  decide +kernel

theorem step92662 : Forces 13 101 10 [2,1,0,0,7,6,0,5,0,8,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44960 : Forces 13 101 9 [2,1,0,0,7,6,0,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step92657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92658⟩, step92659⟩, True.intro⟩, True.intro⟩, step92660⟩, True.intro⟩, step92661⟩, True.intro⟩, step92662⟩, True.intro⟩
  decide +kernel

theorem step92663 : Forces 13 101 10 [2,1,0,0,7,6,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92664 : Forces 13 101 10 [2,1,9,0,7,6,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92665 : Forces 13 101 10 [2,1,0,9,7,6,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92666 : Forces 13 101 10 [2,1,0,0,7,6,9,5,0,0,8,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92667 : Forces 13 101 10 [2,1,0,0,7,6,0,5,9,0,8,4] [] Required := by
  refine priced 9999 [(256,p 0x19314918a41728e612729134618830c2),(513,p 0x19314918a41528e612728d34618830c2),(257,p 0x64a52488e73091c318818c2)] ?_
  decide +kernel

theorem step155792 : Forces 13 101 11 [2,1,0,0,7,6,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155793 : Forces 13 101 11 [2,1,10,0,7,6,0,5,0,9,8,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step155794 : Forces 13 101 11 [2,1,0,10,7,6,0,5,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155795 : Forces 13 101 11 [2,1,0,0,7,6,10,5,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155796 : Forces 13 101 11 [2,1,0,0,7,6,0,5,10,9,8,4] [] Required := by
  refine priced 10000 [(833,p 0x1324e610728d2c518828c2),(417,p 0x1324e610728d24418820c2)] ?_
  decide +kernel

theorem step92668 : Forces 13 101 10 [2,1,0,0,7,6,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step155792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155793⟩, step155794⟩, True.intro⟩, True.intro⟩, step155795⟩, True.intro⟩, step155796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44961 : Forces 13 101 9 [2,1,0,0,7,6,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step92663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92664⟩, step92665⟩, True.intro⟩, True.intro⟩, step92666⟩, True.intro⟩, step92667⟩, step92668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19923 : Forces 13 101 8 [2,1,0,0,7,6,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step44955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44956⟩, step44957⟩, True.intro⟩, True.intro⟩, step44958⟩, True.intro⟩, step44959⟩, step44960⟩, step44961⟩, True.intro⟩
  decide +kernel

theorem step19924 : Forces 13 101 8 [2,1,0,0,0,6,7,5,0,0,0,4] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step19925 : Forces 13 101 8 [2,1,0,0,0,6,0,5,7,0,0,4] [] Required := by
  refine priced 10001 [(417,p 0xcb2629231482e51cc4cf34618830c2),(166,p 0xcb2629231482a49cc44d34618830c2),(334,p 0xcb262922d482649cc3cd24418820c2),(83,p 0xcb25a9229482649cc3cb24418820c2),(167,p 0x64a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step44962 : Forces 13 101 9 [2,1,0,0,0,6,0,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44963 : Forces 13 101 9 [2,1,8,0,0,6,0,5,0,7,0,4] [] Required := by
  refine priced 10000 [(339,p 0x64c5a8c98941528e62678c41862083102),(1017,p 0x64c5a8a94941120e61a58841842082102),(508,p 0x64c5a8a9294111ce61a2108),(339,p 0x16b58739c294a),(848,p 0xb5ac294a)] ?_
  decide +kernel

theorem step44964 : Forces 13 101 9 [2,1,0,8,0,6,0,5,0,7,0,4] [] Required := by
  refine priced 42 [(2,p 0x64c5a8c98941728e622414834618830c2),(2,p 0x64c5a8b94941320e61e314824418820c2),(1,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step92669 : Forces 13 101 10 [2,1,0,0,8,6,0,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92670 : Forces 13 101 10 [2,1,9,0,8,6,0,5,0,7,0,4] [] Required := by
  refine priced 10002 [(172,p 0x3262d464c4a0a94730939478c41862083102),(345,p 0x3262d464c4a0a92730839478c41862083102),(173,p 0x3262d464c4a0a92730839468c41862082902),(689,p 0x19316a2a4a504473982908),(862,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step92671 : Forces 13 101 10 [2,1,0,9,8,6,0,5,0,7,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464c4a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step92672 : Forces 13 101 10 [2,1,0,0,8,6,9,5,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step92673 : Forces 13 101 10 [2,1,0,0,8,6,0,5,9,7,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step155797 : Forces 13 101 11 [2,1,0,0,8,6,0,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155798 : Forces 13 101 11 [2,1,10,0,8,6,0,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155799 : Forces 13 101 11 [2,1,0,10,8,6,0,5,0,7,9,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155800 : Forces 13 101 11 [2,1,0,0,8,6,10,5,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step155801 : Forces 13 101 11 [2,1,0,0,8,6,0,5,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step92674 : Forces 13 101 10 [2,1,0,0,8,6,0,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step155797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155798⟩, step155799⟩, True.intro⟩, True.intro⟩, step155800⟩, True.intro⟩, step155801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44965 : Forces 13 101 9 [2,1,0,0,8,6,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step92669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92670⟩, step92671⟩, True.intro⟩, True.intro⟩, step92672⟩, True.intro⟩, step92673⟩, True.intro⟩, step92674⟩, True.intro⟩
  decide +kernel

theorem step44966 : Forces 13 101 9 [2,1,0,0,0,6,8,5,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step44967 : Forces 13 101 9 [2,1,0,0,0,6,0,5,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92675 : Forces 13 101 10 [2,1,0,0,0,6,0,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92676 : Forces 13 101 10 [2,1,9,0,0,6,0,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155802 : Forces 13 101 11 [2,1,0,9,0,6,0,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155803 : Forces 13 101 11 [2,1,10,9,0,6,0,5,0,7,8,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step155804 : Forces 13 101 11 [2,1,0,9,10,6,0,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155805 : Forces 13 101 11 [2,1,0,9,0,6,10,5,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155806 : Forces 13 101 11 [2,1,0,9,0,6,0,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92677 : Forces 13 101 10 [2,1,0,9,0,6,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step155802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155803⟩, True.intro⟩, step155804⟩, True.intro⟩, step155805⟩, True.intro⟩, step155806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92678 : Forces 13 101 10 [2,1,0,0,9,6,0,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step92679 : Forces 13 101 10 [2,1,0,0,0,6,9,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step92680 : Forces 13 101 10 [2,1,0,0,0,6,0,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44968 : Forces 13 101 9 [2,1,0,0,0,6,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step92675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92676⟩, step92677⟩, step92678⟩, True.intro⟩, step92679⟩, True.intro⟩, step92680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19926 : Forces 13 101 8 [2,1,0,0,0,6,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step44962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44963⟩, step44964⟩, step44965⟩, True.intro⟩, step44966⟩, True.intro⟩, step44967⟩, True.intro⟩, step44968⟩, True.intro⟩
  decide +kernel

theorem step44969 : Forces 13 101 9 [2,1,0,0,0,6,0,5,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44970 : Forces 13 101 9 [2,1,8,0,0,6,0,5,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step92681 : Forces 13 101 10 [2,1,0,8,0,6,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92682 : Forces 13 101 10 [2,1,9,8,0,6,0,5,0,0,7,4] [] Required := by
  refine priced 9999 [(251,p 0x1964c4a0a92731118a40c51862882942),(171,p 0x1964c4a0992731118a40c51862882942),(251,p 0x1964a4a0990730f14a40a51852882942),(164,p 0xcb24a504c839878a520528c2944),(178,p 0x32a92941320e61e2948),(105,p 0x32a92941120e61a2948),(171,p 0xcaa4a50448398314a),(181,p 0xcaa4a50447398314a),(101,p 0xca64a50447398314a),(4,p 0x324a52447398314a),(177,p 0x2e4a52447398314a),(321,p 0x12948739c294a)] ?_
  decide +kernel

theorem step92683 : Forces 13 101 10 [2,1,0,8,9,6,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155807 : Forces 13 101 11 [2,1,0,8,0,6,9,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155808 : Forces 13 101 11 [2,1,10,8,0,6,9,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155809 : Forces 13 101 11 [2,1,0,8,10,6,9,5,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step155810 : Forces 13 101 11 [2,1,0,8,0,6,9,5,10,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step333084 : Forces 13 101 13 [2,1,0,8,0,6,9,5,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333085 : Forces 13 101 13 [2,1,12,8,0,6,9,5,0,10,7,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step333086 : Forces 13 101 13 [2,1,0,8,12,6,9,5,0,10,7,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step333087 : Forces 13 101 13 [2,1,0,8,0,6,9,5,12,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step237656 : Forces 13 101 12 [2,1,0,8,0,6,9,5,0,10,7,4] [] Required := by
  refine splitGap ?_ step333084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333085⟩, True.intro⟩, step333086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155811 : Forces 13 101 11 [2,1,0,8,0,6,9,5,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step237656
  decide +kernel

theorem step92684 : Forces 13 101 10 [2,1,0,8,0,6,9,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step155807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155808⟩, True.intro⟩, step155809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155810⟩, step155811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155812 : Forces 13 101 11 [2,1,0,8,0,6,0,5,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155813 : Forces 13 101 11 [2,1,10,8,0,6,0,5,9,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155814 : Forces 13 101 11 [2,1,0,8,10,6,0,5,9,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155815 : Forces 13 101 11 [2,1,0,8,0,6,10,5,9,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294722414834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step155816 : Forces 13 101 11 [2,1,0,8,0,6,0,5,9,10,7,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step92685 : Forces 13 101 10 [2,1,0,8,0,6,0,5,9,0,7,4] [] Required := by
  refine splitGap ?_ step155812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155813⟩, True.intro⟩, step155814⟩, True.intro⟩, step155815⟩, True.intro⟩, True.intro⟩, step155816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155817 : Forces 13 101 11 [2,1,0,8,0,6,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155818 : Forces 13 101 11 [2,1,10,8,0,6,0,5,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155819 : Forces 13 101 11 [2,1,0,8,10,6,0,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step155820 : Forces 13 101 11 [2,1,0,8,0,6,10,5,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step155821 : Forces 13 101 11 [2,1,0,8,0,6,0,5,10,9,7,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step92686 : Forces 13 101 10 [2,1,0,8,0,6,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step155817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155818⟩, True.intro⟩, step155819⟩, True.intro⟩, step155820⟩, True.intro⟩, step155821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44971 : Forces 13 101 9 [2,1,0,8,0,6,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step92681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92682⟩, True.intro⟩, step92683⟩, True.intro⟩, step92684⟩, True.intro⟩, step92685⟩, step92686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92687 : Forces 13 101 10 [2,1,0,0,8,6,0,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92688 : Forces 13 101 10 [2,1,9,0,8,6,0,5,0,0,7,4] [] Required := by
  refine priced 10005 [(556,p 0x1964b4a0992730839478c41862083102),(1111,p 0xaa64a504473982108),(1666,p 0xa92948739c2108),(1111,p 0x2a4a52),(1667,p 0x5294)] ?_
  decide +kernel

theorem step92689 : Forces 13 101 10 [2,1,0,9,8,6,0,5,0,0,7,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92690 : Forces 13 101 10 [2,1,0,0,8,6,9,5,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step92691 : Forces 13 101 10 [2,1,0,0,8,6,0,5,9,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step155822 : Forces 13 101 11 [2,1,0,0,8,6,0,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step155823 : Forces 13 101 11 [2,1,10,0,8,6,0,5,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155824 : Forces 13 101 11 [2,1,0,10,8,6,0,5,0,9,7,4] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step155825 : Forces 13 101 11 [2,1,0,0,8,6,10,5,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step155826 : Forces 13 101 11 [2,1,0,0,8,6,0,5,10,9,7,4] [] Required := by
  refine priced 10000 [(833,p 0x1324e610728d2c518828c2),(417,p 0x1324e610728d24418820c2)] ?_
  decide +kernel

theorem step92692 : Forces 13 101 10 [2,1,0,0,8,6,0,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step155822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155823⟩, step155824⟩, True.intro⟩, True.intro⟩, step155825⟩, True.intro⟩, step155826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44972 : Forces 13 101 9 [2,1,0,0,8,6,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step92687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92688⟩, step92689⟩, True.intro⟩, True.intro⟩, step92690⟩, True.intro⟩, step92691⟩, step92692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92693 : Forces 13 101 10 [2,1,0,0,0,6,8,5,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step92694 : Forces 13 101 10 [2,1,9,0,0,6,8,5,0,0,7,4] [] Required := by
  refine priced 10002 [(1429,p 0xca64a5025271a58841842082102),(1428,p 0x5d325281a2108),(1429,p 0x55325281a2108)] ?_
  decide +kernel

theorem step155827 : Forces 13 101 11 [2,1,0,9,0,6,8,5,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155828 : Forces 13 101 11 [2,1,10,9,0,6,8,5,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155829 : Forces 13 101 11 [2,1,0,9,10,6,8,5,0,0,7,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step155830 : Forces 13 101 11 [2,1,0,9,0,6,8,5,10,0,7,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822314824418820c2),(834,p 0x192d4922314824418820c2)] ?_
  decide +kernel

theorem step333088 : Forces 13 101 13 [2,1,0,9,0,6,8,5,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333089 : Forces 13 101 13 [2,1,12,9,0,6,8,5,0,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step333090 : Forces 13 101 13 [2,1,0,9,12,6,8,5,0,10,7,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step333091 : Forces 13 101 13 [2,1,0,9,0,6,8,5,12,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step237657 : Forces 13 101 12 [2,1,0,9,0,6,8,5,0,10,7,4] [] Required := by
  refine splitGap ?_ step333088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333089⟩, True.intro⟩, step333090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155831 : Forces 13 101 11 [2,1,0,9,0,6,8,5,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step237657
  decide +kernel

theorem step92695 : Forces 13 101 10 [2,1,0,9,0,6,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step155827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155828⟩, True.intro⟩, step155829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155830⟩, step155831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92696 : Forces 13 101 10 [2,1,0,0,9,6,8,5,0,0,7,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92697 : Forces 13 101 10 [2,1,0,0,0,6,8,5,9,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step155832 : Forces 13 101 11 [2,1,0,0,0,6,8,5,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step155833 : Forces 13 101 11 [2,1,10,0,0,6,8,5,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333092 : Forces 13 101 13 [2,1,0,10,0,6,8,5,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333093 : Forces 13 101 13 [2,1,12,10,0,6,8,5,0,9,7,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step443252 : Forces 13 101 16 [2,1,0,10,12,6,8,5,0,9,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443253 : Forces 13 101 16 [2,1,15,10,12,6,8,5,0,9,7,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443254 : Forces 13 101 16 [2,1,0,10,12,6,8,5,15,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step429049 : Forces 13 101 15 [2,1,0,10,12,6,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step443252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395896 : Forces 13 101 14 [2,1,0,10,12,6,8,5,0,9,7,4] [] Required := by
  refine advance 5 7 ?_ step429049
  decide +kernel

theorem step333094 : Forces 13 101 13 [2,1,0,10,12,6,8,5,0,9,7,4] [] Required := by
  refine advance 6 8 ?_ step395896
  decide +kernel

theorem step333095 : Forces 13 101 13 [2,1,0,10,0,6,8,5,12,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237658 : Forces 13 101 12 [2,1,0,10,0,6,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step333092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333093⟩, True.intro⟩, step333094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155834 : Forces 13 101 11 [2,1,0,10,0,6,8,5,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237658
  decide +kernel

theorem step155835 : Forces 13 101 11 [2,1,0,0,10,6,8,5,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step155836 : Forces 13 101 11 [2,1,0,0,0,6,8,5,10,9,7,4] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step92698 : Forces 13 101 10 [2,1,0,0,0,6,8,5,0,9,7,4] [] Required := by
  refine splitGap ?_ step155832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155833⟩, step155834⟩, step155835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44973 : Forces 13 101 9 [2,1,0,0,0,6,8,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step92693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92694⟩, step92695⟩, step92696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92697⟩, step92698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92699 : Forces 13 101 10 [2,1,0,0,0,6,0,5,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92700 : Forces 13 101 10 [2,1,9,0,0,6,0,5,8,0,7,4] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e62268c41862083102),(2,p 0x192d4914a41320e61a58841842082102),(3,p 0x52941ce7162108),(1,p 0x14a50739c294a),(3,p 0x739c294a)] ?_
  decide +kernel

theorem step92701 : Forces 13 101 10 [2,1,0,9,0,6,0,5,8,0,7,4] [] Required := by
  refine priced 10000 [(120,p 0x19314918a41728e626414834618830c2),(482,p 0x19314918a41524e622394834618828c2),(241,p 0x19314916a41324e61e314824418820c2),(302,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step92702 : Forces 13 101 10 [2,1,0,0,9,6,0,5,8,0,7,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step92703 : Forces 13 101 10 [2,1,0,0,0,6,9,5,8,0,7,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92704 : Forces 13 101 10 [2,1,0,0,0,6,0,5,8,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44974 : Forces 13 101 9 [2,1,0,0,0,6,0,5,8,0,7,4] [] Required := by
  refine splitGap ?_ step92699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92700⟩, step92701⟩, step92702⟩, True.intro⟩, step92703⟩, True.intro⟩, True.intro⟩, step92704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92705 : Forces 13 101 10 [2,1,0,0,0,6,0,5,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92706 : Forces 13 101 10 [2,1,9,0,0,6,0,5,0,8,7,4] [] Required := by
  refine priced 5 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step155837 : Forces 13 101 11 [2,1,0,9,0,6,0,5,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155838 : Forces 13 101 11 [2,1,10,9,0,6,0,5,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155839 : Forces 13 101 11 [2,1,0,9,10,6,0,5,0,8,7,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step155840 : Forces 13 101 11 [2,1,0,9,0,6,10,5,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155841 : Forces 13 101 11 [2,1,0,9,0,6,0,5,10,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step92707 : Forces 13 101 10 [2,1,0,9,0,6,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step155837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155838⟩, True.intro⟩, step155839⟩, True.intro⟩, step155840⟩, True.intro⟩, step155841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92708 : Forces 13 101 10 [2,1,0,0,9,6,0,5,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step92709 : Forces 13 101 10 [2,1,0,0,0,6,9,5,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step92710 : Forces 13 101 10 [2,1,0,0,0,6,0,5,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44975 : Forces 13 101 9 [2,1,0,0,0,6,0,5,0,8,7,4] [] Required := by
  refine splitGap ?_ step92705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92706⟩, step92707⟩, step92708⟩, True.intro⟩, step92709⟩, True.intro⟩, step92710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19927 : Forces 13 101 8 [2,1,0,0,0,6,0,5,0,0,7,4] [] Required := by
  refine splitGap ?_ step44969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44970⟩, step44971⟩, step44972⟩, True.intro⟩, step44973⟩, True.intro⟩, step44974⟩, step44975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9015 : Forces 13 101 7 [2,1,0,0,0,6,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step19920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19921⟩, step19922⟩, step19923⟩, True.intro⟩, step19924⟩, True.intro⟩, step19925⟩, step19926⟩, step19927⟩, True.intro⟩
  decide +kernel

end Pure13L101
