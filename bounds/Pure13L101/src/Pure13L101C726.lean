import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66171 : Forces 13 101 10 [1,7,0,0,0,6,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step193451 : Forces 13 101 12 [1,7,9,0,0,6,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step281913 : Forces 13 101 13 [1,7,9,11,0,6,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step281914 : Forces 13 101 13 [1,7,9,11,12,6,4,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x65344841c420c)] ?_
  decide +kernel

theorem step281915 : Forces 13 101 13 [1,7,9,11,0,6,4,12,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step364765 : Forces 13 101 14 [1,7,9,11,0,6,4,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step412010 : Forces 13 101 15 [1,7,9,11,13,6,4,0,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412011 : Forces 13 101 15 [1,7,9,11,13,6,4,14,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step412012 : Forces 13 101 15 [1,7,9,11,13,6,4,0,12,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364766 : Forces 13 101 14 [1,7,9,11,13,6,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step412010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412011⟩, True.intro⟩, step412012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364767 : Forces 13 101 14 [1,7,9,11,0,6,4,13,12,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step364768 : Forces 13 101 14 [1,7,9,11,0,6,4,0,12,13,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step281916 : Forces 13 101 13 [1,7,9,11,0,6,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step364765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364766⟩, True.intro⟩, True.intro⟩, step364767⟩, True.intro⟩, step364768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281917 : Forces 13 101 13 [1,7,9,11,0,6,4,0,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193452 : Forces 13 101 12 [1,7,9,11,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281914⟩, True.intro⟩, True.intro⟩, step281915⟩, step281916⟩, step281917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193453 : Forces 13 101 12 [1,7,9,0,11,6,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step193454 : Forces 13 101 12 [1,7,9,0,0,6,4,11,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a07922106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step281918 : Forces 13 101 13 [1,7,9,0,0,6,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364769 : Forces 13 101 14 [1,7,9,12,0,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step412013 : Forces 13 101 15 [1,7,9,12,13,6,4,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412014 : Forces 13 101 15 [1,7,9,12,13,6,4,14,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step412015 : Forces 13 101 15 [1,7,9,12,13,6,4,0,11,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364770 : Forces 13 101 14 [1,7,9,12,13,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step412013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412014⟩, True.intro⟩, step412015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364771 : Forces 13 101 14 [1,7,9,12,0,6,4,13,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step364772 : Forces 13 101 14 [1,7,9,12,0,6,4,0,11,13,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step281919 : Forces 13 101 13 [1,7,9,12,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364770⟩, True.intro⟩, True.intro⟩, step364771⟩, True.intro⟩, step364772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364773 : Forces 13 101 14 [1,7,9,0,12,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364774 : Forces 13 101 14 [1,7,9,13,12,6,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step364775 : Forces 13 101 14 [1,7,9,0,12,6,4,13,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step364776 : Forces 13 101 14 [1,7,9,0,12,6,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281920 : Forces 13 101 13 [1,7,9,0,12,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364775⟩, True.intro⟩, step364776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281921 : Forces 13 101 13 [1,7,9,0,0,6,4,12,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step281922 : Forces 13 101 13 [1,7,9,0,0,6,4,0,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193455 : Forces 13 101 12 [1,7,9,0,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281919⟩, step281920⟩, True.intro⟩, True.intro⟩, step281921⟩, True.intro⟩, step281922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193456 : Forces 13 101 12 [1,7,9,0,0,6,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121374 : Forces 13 101 11 [1,7,9,0,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193452⟩, step193453⟩, True.intro⟩, True.intro⟩, step193454⟩, step193455⟩, step193456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66172 : Forces 13 101 10 [1,7,9,0,0,6,4,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121374
  decide +kernel

theorem step193457 : Forces 13 101 12 [1,7,0,9,0,6,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step281923 : Forces 13 101 13 [1,7,11,9,0,6,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step281924 : Forces 13 101 13 [1,7,11,9,12,6,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step364777 : Forces 13 101 14 [1,7,11,9,0,6,4,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step364778 : Forces 13 101 14 [1,7,11,9,13,6,4,12,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step412016 : Forces 13 101 15 [1,7,11,9,0,6,4,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412017 : Forces 13 101 15 [1,7,11,9,14,6,4,12,13,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step412018 : Forces 13 101 15 [1,7,11,9,0,6,4,12,13,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364779 : Forces 13 101 14 [1,7,11,9,0,6,4,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step412016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364780 : Forces 13 101 14 [1,7,11,9,0,6,4,12,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step281925 : Forces 13 101 13 [1,7,11,9,0,6,4,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step364777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364779⟩, step364780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364781 : Forces 13 101 14 [1,7,11,9,0,6,4,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364782 : Forces 13 101 14 [1,7,11,9,13,6,4,0,12,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step412019 : Forces 13 101 15 [1,7,11,9,0,6,4,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412020 : Forces 13 101 15 [1,7,11,9,14,6,4,13,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step412021 : Forces 13 101 15 [1,7,11,9,0,6,4,13,12,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364783 : Forces 13 101 14 [1,7,11,9,0,6,4,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step412019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364784 : Forces 13 101 14 [1,7,11,9,0,6,4,0,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step281926 : Forces 13 101 13 [1,7,11,9,0,6,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step364781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364782⟩, True.intro⟩, True.intro⟩, step364783⟩, True.intro⟩, step364784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281927 : Forces 13 101 13 [1,7,11,9,0,6,4,0,0,12,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(1428,p 0x1344841c314a)] ?_
  decide +kernel

theorem step193458 : Forces 13 101 12 [1,7,11,9,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281924⟩, True.intro⟩, True.intro⟩, step281925⟩, step281926⟩, step281927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281928 : Forces 13 101 13 [1,7,0,9,11,6,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step281929 : Forces 13 101 13 [1,7,12,9,11,6,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step364785 : Forces 13 101 14 [1,7,0,9,11,6,4,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364786 : Forces 13 101 14 [1,7,13,9,11,6,4,12,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step412022 : Forces 13 101 15 [1,7,0,9,11,6,4,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412023 : Forces 13 101 15 [1,7,14,9,11,6,4,12,13,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step412024 : Forces 13 101 15 [1,7,0,9,11,6,4,12,13,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step364787 : Forces 13 101 14 [1,7,0,9,11,6,4,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step412022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364788 : Forces 13 101 14 [1,7,0,9,11,6,4,12,0,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step281930 : Forces 13 101 13 [1,7,0,9,11,6,4,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step364785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364787⟩, step364788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364789 : Forces 13 101 14 [1,7,0,9,11,6,4,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364790 : Forces 13 101 14 [1,7,13,9,11,6,4,0,12,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step364791 : Forces 13 101 14 [1,7,0,9,11,6,4,13,12,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step364792 : Forces 13 101 14 [1,7,0,9,11,6,4,0,12,13,2,3] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step281931 : Forces 13 101 13 [1,7,0,9,11,6,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step364789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364791⟩, True.intro⟩, step364792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281932 : Forces 13 101 13 [1,7,0,9,11,6,4,0,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193459 : Forces 13 101 12 [1,7,0,9,11,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281930⟩, step281931⟩, step281932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281933 : Forces 13 101 13 [1,7,0,9,0,6,4,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step281934 : Forces 13 101 13 [1,7,12,9,0,6,4,11,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step281935 : Forces 13 101 13 [1,7,0,9,12,6,4,11,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step364793 : Forces 13 101 14 [1,7,0,9,0,6,4,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364794 : Forces 13 101 14 [1,7,13,9,0,6,4,11,12,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step364795 : Forces 13 101 14 [1,7,0,9,13,6,4,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step364796 : Forces 13 101 14 [1,7,0,9,0,6,4,11,12,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281936 : Forces 13 101 13 [1,7,0,9,0,6,4,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step364793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364794⟩, True.intro⟩, step364795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281937 : Forces 13 101 13 [1,7,0,9,0,6,4,11,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step193460 : Forces 13 101 12 [1,7,0,9,0,6,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step281933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281934⟩, True.intro⟩, step281935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281936⟩, step281937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281938 : Forces 13 101 13 [1,7,0,9,0,6,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364797 : Forces 13 101 14 [1,7,12,9,0,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364798 : Forces 13 101 14 [1,7,12,9,13,6,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step364799 : Forces 13 101 14 [1,7,12,9,0,6,4,13,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step364800 : Forces 13 101 14 [1,7,12,9,0,6,4,0,11,13,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step281939 : Forces 13 101 13 [1,7,12,9,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364798⟩, True.intro⟩, True.intro⟩, step364799⟩, True.intro⟩, step364800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364801 : Forces 13 101 14 [1,7,0,9,12,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364802 : Forces 13 101 14 [1,7,13,9,12,6,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step412025 : Forces 13 101 15 [1,7,0,9,12,6,4,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412026 : Forces 13 101 15 [1,7,14,9,12,6,4,13,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step412027 : Forces 13 101 15 [1,7,0,9,12,6,4,13,11,14,2,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step364803 : Forces 13 101 14 [1,7,0,9,12,6,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step412025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364804 : Forces 13 101 14 [1,7,0,9,12,6,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281940 : Forces 13 101 13 [1,7,0,9,12,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364803⟩, True.intro⟩, step364804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364805 : Forces 13 101 14 [1,7,0,9,0,6,4,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364806 : Forces 13 101 14 [1,7,13,9,0,6,4,12,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step364807 : Forces 13 101 14 [1,7,0,9,13,6,4,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step412028 : Forces 13 101 15 [1,7,0,9,0,6,4,12,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step412029 : Forces 13 101 15 [1,7,14,9,0,6,4,12,11,13,2,3] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step412030 : Forces 13 101 15 [1,7,0,9,14,6,4,12,11,13,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step364808 : Forces 13 101 14 [1,7,0,9,0,6,4,12,11,13,2,3] [] Required := by
  refine splitGap ?_ step412028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412029⟩, True.intro⟩, step412030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281941 : Forces 13 101 13 [1,7,0,9,0,6,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step364805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364806⟩, True.intro⟩, step364807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364809 : Forces 13 101 14 [1,7,0,9,0,6,4,0,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step364810 : Forces 13 101 14 [1,7,13,9,0,6,4,0,11,12,2,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step364811 : Forces 13 101 14 [1,7,0,9,13,6,4,0,11,12,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step364812 : Forces 13 101 14 [1,7,0,9,0,6,4,13,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step281942 : Forces 13 101 13 [1,7,0,9,0,6,4,0,11,12,2,3] [] Required := by
  refine splitGap ?_ step364809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364810⟩, True.intro⟩, step364811⟩, True.intro⟩, True.intro⟩, step364812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193461 : Forces 13 101 12 [1,7,0,9,0,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281939⟩, True.intro⟩, step281940⟩, True.intro⟩, True.intro⟩, step281941⟩, True.intro⟩, step281942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193462 : Forces 13 101 12 [1,7,0,9,0,6,4,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step121375 : Forces 13 101 11 [1,7,0,9,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193458⟩, True.intro⟩, step193459⟩, True.intro⟩, True.intro⟩, step193460⟩, step193461⟩, step193462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66173 : Forces 13 101 10 [1,7,0,9,0,6,4,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121375
  decide +kernel

theorem step193463 : Forces 13 101 12 [1,7,0,0,9,6,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step193464 : Forces 13 101 12 [1,7,11,0,9,6,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step281943 : Forces 13 101 13 [1,7,0,11,9,6,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step281944 : Forces 13 101 13 [1,7,12,11,9,6,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step364813 : Forces 13 101 14 [1,7,0,11,9,6,4,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364814 : Forces 13 101 14 [1,7,13,11,9,6,4,12,0,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step412031 : Forces 13 101 15 [1,7,0,11,9,6,4,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412032 : Forces 13 101 15 [1,7,14,11,9,6,4,12,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step412033 : Forces 13 101 15 [1,7,0,11,9,6,4,12,13,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364815 : Forces 13 101 14 [1,7,0,11,9,6,4,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step412031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364816 : Forces 13 101 14 [1,7,0,11,9,6,4,12,0,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step281945 : Forces 13 101 13 [1,7,0,11,9,6,4,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step364813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364815⟩, step364816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364817 : Forces 13 101 14 [1,7,0,11,9,6,4,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364818 : Forces 13 101 14 [1,7,13,11,9,6,4,0,12,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step412034 : Forces 13 101 15 [1,7,0,11,9,6,4,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412035 : Forces 13 101 15 [1,7,14,11,9,6,4,13,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step412036 : Forces 13 101 15 [1,7,0,11,9,6,4,13,12,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364819 : Forces 13 101 14 [1,7,0,11,9,6,4,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step412034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364820 : Forces 13 101 14 [1,7,0,11,9,6,4,0,12,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step281946 : Forces 13 101 13 [1,7,0,11,9,6,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step364817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364819⟩, True.intro⟩, step364820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281947 : Forces 13 101 13 [1,7,0,11,9,6,4,0,0,12,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c420c24318818c2),(1666,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step193465 : Forces 13 101 12 [1,7,0,11,9,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281945⟩, step281946⟩, step281947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193466 : Forces 13 101 12 [1,7,0,0,9,6,4,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step281948 : Forces 13 101 13 [1,7,0,0,9,6,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step281949 : Forces 13 101 13 [1,7,12,0,9,6,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step364821 : Forces 13 101 14 [1,7,0,12,9,6,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364822 : Forces 13 101 14 [1,7,13,12,9,6,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step412037 : Forces 13 101 15 [1,7,0,12,9,6,4,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412038 : Forces 13 101 15 [1,7,14,12,9,6,4,13,11,0,2,3] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step412039 : Forces 13 101 15 [1,7,0,12,9,6,4,13,11,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364823 : Forces 13 101 14 [1,7,0,12,9,6,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step412037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364824 : Forces 13 101 14 [1,7,0,12,9,6,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step281950 : Forces 13 101 13 [1,7,0,12,9,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364823⟩, True.intro⟩, step364824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364825 : Forces 13 101 14 [1,7,0,0,9,6,4,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step412040 : Forces 13 101 15 [1,7,13,0,9,6,4,12,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412041 : Forces 13 101 15 [1,7,13,14,9,6,4,12,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step412042 : Forces 13 101 15 [1,7,13,0,9,6,4,12,11,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364826 : Forces 13 101 14 [1,7,13,0,9,6,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step412040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364827 : Forces 13 101 14 [1,7,0,13,9,6,4,12,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step364828 : Forces 13 101 14 [1,7,0,0,9,6,4,12,11,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step281951 : Forces 13 101 13 [1,7,0,0,9,6,4,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step364825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364826⟩, step364827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281952 : Forces 13 101 13 [1,7,0,0,9,6,4,0,11,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x1121071218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step193467 : Forces 13 101 12 [1,7,0,0,9,6,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281949⟩, step281950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281951⟩, True.intro⟩, step281952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193468 : Forces 13 101 12 [1,7,0,0,9,6,4,0,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x4d121071218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step121376 : Forces 13 101 11 [1,7,0,0,9,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193464⟩, step193465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193466⟩, step193467⟩, step193468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66174 : Forces 13 101 10 [1,7,0,0,9,6,4,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121376
  decide +kernel

theorem step193469 : Forces 13 101 12 [1,7,0,0,0,6,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step193470 : Forces 13 101 12 [1,7,11,0,0,6,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step281953 : Forces 13 101 13 [1,7,0,11,0,6,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step281954 : Forces 13 101 13 [1,7,12,11,0,6,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step412043 : Forces 13 101 15 [1,7,0,11,12,6,4,9,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step412044 : Forces 13 101 15 [1,7,14,11,12,6,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step412045 : Forces 13 101 15 [1,7,0,11,12,6,4,9,14,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step412046 : Forces 13 101 15 [1,7,0,11,12,6,4,9,0,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step364829 : Forces 13 101 14 [1,7,0,11,12,6,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step412043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412045⟩, step412046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281955 : Forces 13 101 13 [1,7,0,11,12,6,4,9,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364829
  decide +kernel

theorem step412047 : Forces 13 101 15 [1,7,0,11,0,6,4,9,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step412048 : Forces 13 101 15 [1,7,14,11,0,6,4,9,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step412049 : Forces 13 101 15 [1,7,0,11,14,6,4,9,12,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412050 : Forces 13 101 15 [1,7,0,11,0,6,4,9,12,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step364830 : Forces 13 101 14 [1,7,0,11,0,6,4,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step412047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412048⟩, True.intro⟩, step412049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281956 : Forces 13 101 13 [1,7,0,11,0,6,4,9,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364830
  decide +kernel

theorem step281957 : Forces 13 101 13 [1,7,0,11,0,6,4,9,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x12948629418c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step193471 : Forces 13 101 12 [1,7,0,11,0,6,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step281953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281954⟩, True.intro⟩, step281955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281956⟩, step281957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193472 : Forces 13 101 12 [1,7,0,0,11,6,4,9,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step281958 : Forces 13 101 13 [1,7,0,0,0,6,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step281959 : Forces 13 101 13 [1,7,12,0,0,6,4,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step412051 : Forces 13 101 15 [1,7,0,12,0,6,4,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step435776 : Forces 13 101 16 [1,7,14,12,0,6,4,9,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435777 : Forces 13 101 16 [1,7,14,12,15,6,4,9,11,0,2,3] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step435778 : Forces 13 101 16 [1,7,14,12,0,6,4,9,11,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step412052 : Forces 13 101 15 [1,7,14,12,0,6,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step435776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412053 : Forces 13 101 15 [1,7,0,12,14,6,4,9,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step412054 : Forces 13 101 15 [1,7,0,12,0,6,4,9,11,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step364831 : Forces 13 101 14 [1,7,0,12,0,6,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step412051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412052⟩, True.intro⟩, step412053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281960 : Forces 13 101 13 [1,7,0,12,0,6,4,9,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364831
  decide +kernel

theorem step281961 : Forces 13 101 13 [1,7,0,0,12,6,4,9,11,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281962 : Forces 13 101 13 [1,7,0,0,0,6,4,9,11,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step193473 : Forces 13 101 12 [1,7,0,0,0,6,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step281958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281959⟩, step281960⟩, step281961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193474 : Forces 13 101 12 [1,7,0,0,0,6,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121377 : Forces 13 101 11 [1,7,0,0,0,6,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step193469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193470⟩, step193471⟩, step193472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193473⟩, step193474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66175 : Forces 13 101 10 [1,7,0,0,0,6,4,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121377
  decide +kernel

theorem step193475 : Forces 13 101 12 [1,7,0,0,0,6,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step281963 : Forces 13 101 13 [1,7,11,0,0,6,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364832 : Forces 13 101 14 [1,7,11,12,0,6,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364833 : Forces 13 101 14 [1,7,11,12,13,6,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364834 : Forces 13 101 14 [1,7,11,12,0,6,4,13,9,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step364835 : Forces 13 101 14 [1,7,11,12,0,6,4,0,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step281964 : Forces 13 101 13 [1,7,11,12,0,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364833⟩, True.intro⟩, True.intro⟩, step364834⟩, True.intro⟩, step364835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281965 : Forces 13 101 13 [1,7,11,0,12,6,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step364836 : Forces 13 101 14 [1,7,11,0,0,6,4,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step364837 : Forces 13 101 14 [1,7,11,13,0,6,4,12,9,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step364838 : Forces 13 101 14 [1,7,11,0,13,6,4,12,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step364839 : Forces 13 101 14 [1,7,11,0,0,6,4,12,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step281966 : Forces 13 101 13 [1,7,11,0,0,6,4,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step364836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364837⟩, step364838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281967 : Forces 13 101 13 [1,7,11,0,0,6,4,0,9,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x99083884187962106)] ?_
  decide +kernel

theorem step193476 : Forces 13 101 12 [1,7,11,0,0,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281964⟩, step281965⟩, True.intro⟩, True.intro⟩, step281966⟩, True.intro⟩, step281967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281968 : Forces 13 101 13 [1,7,0,11,0,6,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364840 : Forces 13 101 14 [1,7,12,11,0,6,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364841 : Forces 13 101 14 [1,7,12,11,13,6,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364842 : Forces 13 101 14 [1,7,12,11,0,6,4,13,9,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step364843 : Forces 13 101 14 [1,7,12,11,0,6,4,0,9,13,2,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step281969 : Forces 13 101 13 [1,7,12,11,0,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364841⟩, True.intro⟩, True.intro⟩, step364842⟩, True.intro⟩, step364843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364844 : Forces 13 101 14 [1,7,0,11,12,6,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step412055 : Forces 13 101 15 [1,7,13,11,12,6,4,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412056 : Forces 13 101 15 [1,7,13,11,12,6,4,14,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step412057 : Forces 13 101 15 [1,7,13,11,12,6,4,0,9,14,2,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step364845 : Forces 13 101 14 [1,7,13,11,12,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step412055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412056⟩, True.intro⟩, step412057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364846 : Forces 13 101 14 [1,7,0,11,12,6,4,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step364847 : Forces 13 101 14 [1,7,0,11,12,6,4,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281970 : Forces 13 101 13 [1,7,0,11,12,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364846⟩, True.intro⟩, step364847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364848 : Forces 13 101 14 [1,7,0,11,0,6,4,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364849 : Forces 13 101 14 [1,7,13,11,0,6,4,12,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step412058 : Forces 13 101 15 [1,7,0,11,13,6,4,12,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412059 : Forces 13 101 15 [1,7,14,11,13,6,4,12,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step412060 : Forces 13 101 15 [1,7,0,11,13,6,4,12,9,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364850 : Forces 13 101 14 [1,7,0,11,13,6,4,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step412058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364851 : Forces 13 101 14 [1,7,0,11,0,6,4,12,9,13,2,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step281971 : Forces 13 101 13 [1,7,0,11,0,6,4,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step364848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364849⟩, True.intro⟩, step364850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364852 : Forces 13 101 14 [1,7,0,11,0,6,4,0,9,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step364853 : Forces 13 101 14 [1,7,13,11,0,6,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step364854 : Forces 13 101 14 [1,7,0,11,13,6,4,0,9,12,2,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step364855 : Forces 13 101 14 [1,7,0,11,0,6,4,13,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step281972 : Forces 13 101 13 [1,7,0,11,0,6,4,0,9,12,2,3] [] Required := by
  refine splitGap ?_ step364852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364853⟩, True.intro⟩, step364854⟩, True.intro⟩, True.intro⟩, step364855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193477 : Forces 13 101 12 [1,7,0,11,0,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281969⟩, True.intro⟩, step281970⟩, True.intro⟩, True.intro⟩, step281971⟩, True.intro⟩, step281972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281973 : Forces 13 101 13 [1,7,0,0,11,6,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step364856 : Forces 13 101 14 [1,7,12,0,11,6,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412061 : Forces 13 101 15 [1,7,12,13,11,6,4,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412062 : Forces 13 101 15 [1,7,12,13,11,6,4,14,9,0,2,3] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step412063 : Forces 13 101 15 [1,7,12,13,11,6,4,0,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364857 : Forces 13 101 14 [1,7,12,13,11,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step412061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412062⟩, True.intro⟩, step412063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364858 : Forces 13 101 14 [1,7,12,0,11,6,4,13,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step364859 : Forces 13 101 14 [1,7,12,0,11,6,4,0,9,13,2,3] [] Required := by
  refine priced 4 [(1,p 0x26420e2106162106)] ?_
  decide +kernel

theorem step281974 : Forces 13 101 13 [1,7,12,0,11,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364858⟩, True.intro⟩, step364859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364860 : Forces 13 101 14 [1,7,0,12,11,6,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364861 : Forces 13 101 14 [1,7,13,12,11,6,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step364862 : Forces 13 101 14 [1,7,0,12,11,6,4,13,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step412064 : Forces 13 101 15 [1,7,0,12,11,6,4,0,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step412065 : Forces 13 101 15 [1,7,14,12,11,6,4,0,9,13,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step412066 : Forces 13 101 15 [1,7,0,12,11,6,4,14,9,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step364863 : Forces 13 101 14 [1,7,0,12,11,6,4,0,9,13,2,3] [] Required := by
  refine splitGap ?_ step412064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281975 : Forces 13 101 13 [1,7,0,12,11,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364862⟩, True.intro⟩, step364863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281976 : Forces 13 101 13 [1,7,0,0,11,6,4,12,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step281977 : Forces 13 101 13 [1,7,0,0,11,6,4,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193478 : Forces 13 101 12 [1,7,0,0,11,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281974⟩, step281975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281976⟩, True.intro⟩, step281977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281978 : Forces 13 101 13 [1,7,0,0,0,6,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step281979 : Forces 13 101 13 [1,7,12,0,0,6,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364864 : Forces 13 101 14 [1,7,0,12,0,6,4,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364865 : Forces 13 101 14 [1,7,13,12,0,6,4,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step412067 : Forces 13 101 15 [1,7,0,12,13,6,4,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412068 : Forces 13 101 15 [1,7,14,12,13,6,4,11,9,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step412069 : Forces 13 101 15 [1,7,0,12,13,6,4,11,9,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364866 : Forces 13 101 14 [1,7,0,12,13,6,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step412067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364867 : Forces 13 101 14 [1,7,0,12,0,6,4,11,9,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281980 : Forces 13 101 13 [1,7,0,12,0,6,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step364864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364865⟩, True.intro⟩, step364866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364868 : Forces 13 101 14 [1,7,0,0,12,6,4,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step364869 : Forces 13 101 14 [1,7,13,0,12,6,4,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step412070 : Forces 13 101 15 [1,7,0,13,12,6,4,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412071 : Forces 13 101 15 [1,7,14,13,12,6,4,11,9,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step412072 : Forces 13 101 15 [1,7,0,13,12,6,4,11,9,14,2,3] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step364870 : Forces 13 101 14 [1,7,0,13,12,6,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step412070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364871 : Forces 13 101 14 [1,7,0,0,12,6,4,11,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281981 : Forces 13 101 13 [1,7,0,0,12,6,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step364868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364869⟩, step364870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281982 : Forces 13 101 13 [1,7,0,0,0,6,4,11,9,12,2,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step193479 : Forces 13 101 12 [1,7,0,0,0,6,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281979⟩, step281980⟩, step281981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193480 : Forces 13 101 12 [1,7,0,0,0,6,4,0,9,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step121378 : Forces 13 101 11 [1,7,0,0,0,6,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step193475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193476⟩, step193477⟩, step193478⟩, True.intro⟩, True.intro⟩, step193479⟩, True.intro⟩, step193480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66176 : Forces 13 101 10 [1,7,0,0,0,6,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step121378
  decide +kernel

theorem step66177 : Forces 13 101 10 [1,7,0,0,0,6,4,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x1344841c69218c6),(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step31238 : Forces 13 101 9 [1,7,0,0,0,6,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66172⟩, step66173⟩, step66174⟩, True.intro⟩, True.intro⟩, step66175⟩, step66176⟩, step66177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14186 : Forces 13 101 8 [1,7,0,0,0,6,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31238
  decide +kernel

end Pure13L101
