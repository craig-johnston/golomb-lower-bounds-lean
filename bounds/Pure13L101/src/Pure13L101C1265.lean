import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37614 : Forces 13 101 9 [1,0,0,7,0,3,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step139610 : Forces 13 101 11 [1,8,0,7,0,3,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216857 : Forces 13 101 12 [1,8,10,7,0,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216858 : Forces 13 101 12 [1,8,10,7,11,3,0,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step309709 : Forces 13 101 13 [1,8,10,7,0,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309710 : Forces 13 101 13 [1,8,10,7,12,3,11,0,5,0,4,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step309711 : Forces 13 101 13 [1,8,10,7,0,3,11,12,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step309712 : Forces 13 101 13 [1,8,10,7,0,3,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216859 : Forces 13 101 12 [1,8,10,7,0,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309710⟩, True.intro⟩, True.intro⟩, step309711⟩, True.intro⟩, step309712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309713 : Forces 13 101 13 [1,8,10,7,0,3,0,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309714 : Forces 13 101 13 [1,8,10,7,12,3,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step309715 : Forces 13 101 13 [1,8,10,7,0,3,12,11,5,0,4,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step309716 : Forces 13 101 13 [1,8,10,7,0,3,0,11,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step216860 : Forces 13 101 12 [1,8,10,7,0,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step309713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309714⟩, True.intro⟩, step309715⟩, True.intro⟩, True.intro⟩, step309716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216861 : Forces 13 101 12 [1,8,10,7,0,3,0,0,5,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step139611 : Forces 13 101 11 [1,8,10,7,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216858⟩, True.intro⟩, step216859⟩, step216860⟩, True.intro⟩, step216861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216862 : Forces 13 101 12 [1,8,0,7,10,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step216863 : Forces 13 101 12 [1,8,11,7,10,3,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step309717 : Forces 13 101 13 [1,8,0,7,10,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309718 : Forces 13 101 13 [1,8,12,7,10,3,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step309719 : Forces 13 101 13 [1,8,0,7,10,3,11,12,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step309720 : Forces 13 101 13 [1,8,0,7,10,3,11,0,5,12,4,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step216864 : Forces 13 101 12 [1,8,0,7,10,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309719⟩, True.intro⟩, step309720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309721 : Forces 13 101 13 [1,8,0,7,10,3,0,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309722 : Forces 13 101 13 [1,8,12,7,10,3,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step309723 : Forces 13 101 13 [1,8,0,7,10,3,12,11,5,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0x19314918a40a51c528c34618830c2),(323,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step309724 : Forces 13 101 13 [1,8,0,7,10,3,0,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216865 : Forces 13 101 12 [1,8,0,7,10,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step309721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309723⟩, True.intro⟩, True.intro⟩, step309724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216866 : Forces 13 101 12 [1,8,0,7,10,3,0,0,5,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step139612 : Forces 13 101 11 [1,8,0,7,10,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216864⟩, step216865⟩, True.intro⟩, step216866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216867 : Forces 13 101 12 [1,8,0,7,0,3,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step309725 : Forces 13 101 13 [1,8,11,7,0,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309726 : Forces 13 101 13 [1,8,11,7,12,3,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step309727 : Forces 13 101 13 [1,8,11,7,0,3,10,12,5,0,4,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step309728 : Forces 13 101 13 [1,8,11,7,0,3,10,0,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216868 : Forces 13 101 12 [1,8,11,7,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309726⟩, True.intro⟩, True.intro⟩, step309727⟩, True.intro⟩, step309728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309729 : Forces 13 101 13 [1,8,0,7,11,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step309730 : Forces 13 101 13 [1,8,12,7,11,3,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step309731 : Forces 13 101 13 [1,8,0,7,11,3,10,12,5,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c628c3c618830c2),(1333,p 0x18c6)] ?_
  decide +kernel

theorem step309732 : Forces 13 101 13 [1,8,0,7,11,3,10,0,5,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step216869 : Forces 13 101 12 [1,8,0,7,11,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309731⟩, True.intro⟩, step309732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309733 : Forces 13 101 13 [1,8,0,7,0,3,10,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309734 : Forces 13 101 13 [1,8,12,7,0,3,10,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step309735 : Forces 13 101 13 [1,8,0,7,12,3,10,11,5,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c628c3c618830c2),(1333,p 0x18c6)] ?_
  decide +kernel

theorem step309736 : Forces 13 101 13 [1,8,0,7,0,3,10,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216870 : Forces 13 101 12 [1,8,0,7,0,3,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step309733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309734⟩, True.intro⟩, step309735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216871 : Forces 13 101 12 [1,8,0,7,0,3,10,0,5,11,4,2] [] Required := by
  refine priced 10000 [(909,p 0x2a4a0e25061e394824418820c2),(455,p 0x264a0e21061e314824418820c2),(454,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step139613 : Forces 13 101 11 [1,8,0,7,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216868⟩, True.intro⟩, step216869⟩, True.intro⟩, True.intro⟩, step216870⟩, True.intro⟩, step216871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216872 : Forces 13 101 12 [1,8,0,7,0,3,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309737 : Forces 13 101 13 [1,8,11,7,0,3,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309738 : Forces 13 101 13 [1,8,11,7,12,3,0,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309739 : Forces 13 101 13 [1,8,11,7,0,3,12,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309740 : Forces 13 101 13 [1,8,11,7,0,3,0,10,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216873 : Forces 13 101 12 [1,8,11,7,0,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309738⟩, True.intro⟩, step309739⟩, True.intro⟩, True.intro⟩, step309740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309741 : Forces 13 101 13 [1,8,0,7,11,3,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step309742 : Forces 13 101 13 [1,8,12,7,11,3,0,10,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step309743 : Forces 13 101 13 [1,8,0,7,11,3,12,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309744 : Forces 13 101 13 [1,8,0,7,11,3,0,10,5,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step216874 : Forces 13 101 12 [1,8,0,7,11,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309743⟩, True.intro⟩, True.intro⟩, step309744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309745 : Forces 13 101 13 [1,8,0,7,0,3,11,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step309746 : Forces 13 101 13 [1,8,12,7,0,3,11,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step309747 : Forces 13 101 13 [1,8,0,7,12,3,11,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309748 : Forces 13 101 13 [1,8,0,7,0,3,11,10,5,12,4,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step216875 : Forces 13 101 12 [1,8,0,7,0,3,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309746⟩, True.intro⟩, step309747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216876 : Forces 13 101 12 [1,8,0,7,0,3,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step139614 : Forces 13 101 11 [1,8,0,7,0,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step216872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216873⟩, True.intro⟩, step216874⟩, True.intro⟩, step216875⟩, True.intro⟩, True.intro⟩, step216876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139615 : Forces 13 101 11 [1,8,0,7,0,3,0,0,5,10,4,2] [] Required := by
  refine priced 9998 [(833,p 0x65324e61e394824418820c2),(1250,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step79194 : Forces 13 101 10 [1,8,0,7,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139611⟩, True.intro⟩, step139612⟩, True.intro⟩, step139613⟩, step139614⟩, True.intro⟩, step139615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37615 : Forces 13 101 9 [1,8,0,7,0,3,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79194
  decide +kernel

theorem step37616 : Forces 13 101 9 [1,0,8,7,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step79195 : Forces 13 101 10 [1,0,0,7,8,3,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step309749 : Forces 13 101 13 [1,9,0,7,8,3,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step309750 : Forces 13 101 13 [1,9,12,7,8,3,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step309751 : Forces 13 101 13 [1,9,0,7,8,3,12,0,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step309752 : Forces 13 101 13 [1,9,0,7,8,3,0,12,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step309753 : Forces 13 101 13 [1,9,0,7,8,3,0,0,5,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step216877 : Forces 13 101 12 [1,9,0,7,8,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309751⟩, step309752⟩, True.intro⟩, step309753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139616 : Forces 13 101 11 [1,9,0,7,8,3,0,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step216877
  decide +kernel

theorem step79196 : Forces 13 101 10 [1,9,0,7,8,3,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139616
  decide +kernel

theorem step79197 : Forces 13 101 10 [1,0,9,7,8,3,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step79198 : Forces 13 101 10 [1,0,0,7,8,3,9,0,5,0,4,2] [] Required := by
  refine priced 9998 [(385,p 0xc98a49525071283084146922082),(384,p 0x64c524a9283894184922082),(385,p 0x64c52499283894184922082),(384,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step79199 : Forces 13 101 10 [1,0,0,7,8,3,0,9,5,0,4,2] [] Required := by
  refine priced 204 [(3,p 0x19314918a41728e612728839079a3082),(14,p 0x19314918a41324e61072873906962882),(6,p 0xc98a4911ce60e728739048e1882),(1,p 0x64c52478e730739438a1082)] ?_
  decide +kernel

theorem step79200 : Forces 13 101 10 [1,0,0,7,8,3,0,0,5,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step37617 : Forces 13 101 9 [1,0,0,7,8,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step79195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79196⟩, step79197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79198⟩, step79199⟩, True.intro⟩, step79200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37618 : Forces 13 101 9 [1,0,0,7,0,3,8,0,5,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step79201 : Forces 13 101 10 [1,0,0,7,0,3,0,8,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step216878 : Forces 13 101 12 [1,9,0,7,0,3,0,8,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step309754 : Forces 13 101 13 [1,9,11,7,0,3,0,8,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309755 : Forces 13 101 13 [1,9,11,7,12,3,0,8,5,0,4,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520a94730939439c8),(323,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step309756 : Forces 13 101 13 [1,9,11,7,0,3,12,8,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step309757 : Forces 13 101 13 [1,9,11,7,0,3,0,8,5,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step216879 : Forces 13 101 12 [1,9,11,7,0,3,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step309754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309755⟩, True.intro⟩, step309756⟩, True.intro⟩, True.intro⟩, step309757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216880 : Forces 13 101 12 [1,9,0,7,11,3,0,8,5,0,4,2] [] Required := by
  refine priced 84 [(1,p 0xc98a48c520b94730939441c834618830c2),(2,p 0xc98a48c520992730939441c834618830c2),(6,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step216881 : Forces 13 101 12 [1,9,0,7,0,3,11,8,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x326292314822394834418820c2)] ?_
  decide +kernel

theorem step216882 : Forces 13 101 12 [1,9,0,7,0,3,0,8,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step139617 : Forces 13 101 11 [1,9,0,7,0,3,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step216878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216879⟩, True.intro⟩, step216880⟩, True.intro⟩, step216881⟩, True.intro⟩, True.intro⟩, step216882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79202 : Forces 13 101 10 [1,9,0,7,0,3,0,8,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139617
  decide +kernel

theorem step79203 : Forces 13 101 10 [1,0,9,7,0,3,0,8,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394818a3122082),(1,p 0x19314914a41324e61e394818a3122082)] ?_
  decide +kernel

theorem step79204 : Forces 13 101 10 [1,0,0,7,9,3,0,8,5,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41324e61272873906962882),(527,p 0xc98a48c52099273093946922082),(526,p 0xa52838a1082)] ?_
  decide +kernel

theorem step79205 : Forces 13 101 10 [1,0,0,7,0,3,9,8,5,0,4,2] [] Required := by
  refine priced 9999 [(385,p 0x64c52452904472906922082),(384,p 0x64c52452903c72904922082),(385,p 0x3262923c72904922082),(384,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step79206 : Forces 13 101 10 [1,0,0,7,0,3,0,8,5,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37619 : Forces 13 101 9 [1,0,0,7,0,3,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step79201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79202⟩, step79203⟩, True.intro⟩, step79204⟩, True.intro⟩, step79205⟩, True.intro⟩, True.intro⟩, step79206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37620 : Forces 13 101 9 [1,0,0,7,0,3,0,0,5,8,4,2] [] Required := by
  refine priced 10000 [(625,p 0xca649cc3c72904922082),(313,p 0x9a641cc3c62904922082),(312,p 0x9a241cc3c629048e1882),(781,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16893 : Forces 13 101 8 [1,0,0,7,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step37614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37615⟩, step37616⟩, True.intro⟩, step37617⟩, True.intro⟩, step37618⟩, step37619⟩, True.intro⟩, step37620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37621 : Forces 13 101 9 [1,0,0,0,7,3,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step216883 : Forces 13 101 12 [1,8,0,0,7,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step309758 : Forces 13 101 13 [1,8,11,0,7,3,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step309759 : Forces 13 101 13 [1,8,11,12,7,3,0,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step381414 : Forces 13 101 14 [1,8,11,0,7,3,12,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step381415 : Forces 13 101 14 [1,8,11,13,7,3,12,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step420733 : Forces 13 101 15 [1,8,11,0,7,3,12,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420734 : Forces 13 101 15 [1,8,11,14,7,3,12,13,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step420735 : Forces 13 101 15 [1,8,11,0,7,3,12,13,5,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381416 : Forces 13 101 14 [1,8,11,0,7,3,12,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step420733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381417 : Forces 13 101 14 [1,8,11,0,7,3,12,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309760 : Forces 13 101 13 [1,8,11,0,7,3,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381416⟩, True.intro⟩, step381417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381418 : Forces 13 101 14 [1,8,11,0,7,3,0,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381419 : Forces 13 101 14 [1,8,11,13,7,3,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step420736 : Forces 13 101 15 [1,8,11,0,7,3,13,12,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step420737 : Forces 13 101 15 [1,8,11,14,7,3,13,12,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step420738 : Forces 13 101 15 [1,8,11,0,7,3,13,12,5,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381420 : Forces 13 101 14 [1,8,11,0,7,3,13,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step420736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381421 : Forces 13 101 14 [1,8,11,0,7,3,0,12,5,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309761 : Forces 13 101 13 [1,8,11,0,7,3,0,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step381418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381419⟩, True.intro⟩, True.intro⟩, step381420⟩, True.intro⟩, True.intro⟩, step381421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309762 : Forces 13 101 13 [1,8,11,0,7,3,0,0,5,12,4,2] [] Required := by
  refine priced 4 [(1,p 0x4cf1ce6162106),(1,p 0x133c73982108)] ?_
  decide +kernel

theorem step216884 : Forces 13 101 12 [1,8,11,0,7,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309759⟩, True.intro⟩, True.intro⟩, step309760⟩, step309761⟩, True.intro⟩, step309762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309763 : Forces 13 101 13 [1,8,0,11,7,3,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step309764 : Forces 13 101 13 [1,8,12,11,7,3,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step381422 : Forces 13 101 14 [1,8,0,11,7,3,12,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381423 : Forces 13 101 14 [1,8,13,11,7,3,12,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step381424 : Forces 13 101 14 [1,8,0,11,7,3,12,13,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step381425 : Forces 13 101 14 [1,8,0,11,7,3,12,0,5,13,4,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step309765 : Forces 13 101 13 [1,8,0,11,7,3,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381424⟩, True.intro⟩, step381425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381426 : Forces 13 101 14 [1,8,0,11,7,3,0,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381427 : Forces 13 101 14 [1,8,13,11,7,3,0,12,5,0,4,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step381428 : Forces 13 101 14 [1,8,0,11,7,3,13,12,5,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step381429 : Forces 13 101 14 [1,8,0,11,7,3,0,12,5,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step309766 : Forces 13 101 13 [1,8,0,11,7,3,0,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step381426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381428⟩, True.intro⟩, True.intro⟩, step381429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309767 : Forces 13 101 13 [1,8,0,11,7,3,0,0,5,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step216885 : Forces 13 101 12 [1,8,0,11,7,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309765⟩, step309766⟩, True.intro⟩, step309767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309768 : Forces 13 101 13 [1,8,0,0,7,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step309769 : Forces 13 101 13 [1,8,12,0,7,3,11,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step381430 : Forces 13 101 14 [1,8,0,12,7,3,11,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381431 : Forces 13 101 14 [1,8,13,12,7,3,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step381432 : Forces 13 101 14 [1,8,0,12,7,3,11,13,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step381433 : Forces 13 101 14 [1,8,0,12,7,3,11,0,5,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step309770 : Forces 13 101 13 [1,8,0,12,7,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step381430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381432⟩, True.intro⟩, step381433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381434 : Forces 13 101 14 [1,8,0,0,7,3,11,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step381435 : Forces 13 101 14 [1,8,13,0,7,3,11,12,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step381436 : Forces 13 101 14 [1,8,0,13,7,3,11,12,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step381437 : Forces 13 101 14 [1,8,0,0,7,3,11,12,5,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step309771 : Forces 13 101 13 [1,8,0,0,7,3,11,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step381434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381435⟩, step381436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309772 : Forces 13 101 13 [1,8,0,0,7,3,11,0,5,12,4,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step216886 : Forces 13 101 12 [1,8,0,0,7,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309769⟩, step309770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309771⟩, True.intro⟩, step309772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309773 : Forces 13 101 13 [1,8,0,0,7,3,0,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step381438 : Forces 13 101 14 [1,8,12,0,7,3,0,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381439 : Forces 13 101 14 [1,8,12,13,7,3,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step381440 : Forces 13 101 14 [1,8,12,0,7,3,13,11,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step420739 : Forces 13 101 15 [1,8,12,0,7,3,0,11,5,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420740 : Forces 13 101 15 [1,8,12,14,7,3,0,11,5,13,4,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step420741 : Forces 13 101 15 [1,8,12,0,7,3,14,11,5,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step381441 : Forces 13 101 14 [1,8,12,0,7,3,0,11,5,13,4,2] [] Required := by
  refine splitGap ?_ step420739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420740⟩, True.intro⟩, True.intro⟩, step420741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309774 : Forces 13 101 13 [1,8,12,0,7,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step381438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381439⟩, True.intro⟩, True.intro⟩, step381440⟩, True.intro⟩, True.intro⟩, step381441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381442 : Forces 13 101 14 [1,8,0,12,7,3,0,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step381443 : Forces 13 101 14 [1,8,13,12,7,3,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step381444 : Forces 13 101 14 [1,8,0,12,7,3,13,11,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step381445 : Forces 13 101 14 [1,8,0,12,7,3,0,11,5,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step309775 : Forces 13 101 13 [1,8,0,12,7,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step381442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381444⟩, True.intro⟩, True.intro⟩, step381445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381446 : Forces 13 101 14 [1,8,0,0,7,3,12,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step381447 : Forces 13 101 14 [1,8,13,0,7,3,12,11,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step381448 : Forces 13 101 14 [1,8,0,13,7,3,12,11,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step381449 : Forces 13 101 14 [1,8,0,0,7,3,12,11,5,13,4,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step309776 : Forces 13 101 13 [1,8,0,0,7,3,12,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step381446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381447⟩, step381448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309777 : Forces 13 101 13 [1,8,0,0,7,3,0,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step216887 : Forces 13 101 12 [1,8,0,0,7,3,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step309773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309774⟩, step309775⟩, True.intro⟩, True.intro⟩, step309776⟩, True.intro⟩, True.intro⟩, step309777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216888 : Forces 13 101 12 [1,8,0,0,7,3,0,0,5,11,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x4d11ce60e728d24318818c2),(1428,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step139618 : Forces 13 101 11 [1,8,0,0,7,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216884⟩, step216885⟩, True.intro⟩, True.intro⟩, step216886⟩, step216887⟩, True.intro⟩, step216888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79207 : Forces 13 101 10 [1,8,0,0,7,3,0,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step139618
  decide +kernel

theorem step37622 : Forces 13 101 9 [1,8,0,0,7,3,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79207
  decide +kernel

theorem step79208 : Forces 13 101 10 [1,0,8,0,7,3,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step79209 : Forces 13 101 10 [1,9,8,0,7,3,0,0,5,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step79210 : Forces 13 101 10 [1,0,8,9,7,3,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step216889 : Forces 13 101 12 [1,0,8,0,7,3,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step216890 : Forces 13 101 12 [1,11,8,0,7,3,9,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step216891 : Forces 13 101 12 [1,0,8,11,7,3,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step216892 : Forces 13 101 12 [1,0,8,0,7,3,9,11,5,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step216893 : Forces 13 101 12 [1,0,8,0,7,3,9,0,5,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x13210710830d10830e1882)] ?_
  decide +kernel

theorem step139619 : Forces 13 101 11 [1,0,8,0,7,3,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216890⟩, True.intro⟩, step216891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216892⟩, True.intro⟩, step216893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79211 : Forces 13 101 10 [1,0,8,0,7,3,9,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step139619
  decide +kernel

theorem step79212 : Forces 13 101 10 [1,0,8,0,7,3,0,9,5,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41324e612728f1883162882),(527,p 0x19314918a41324e612728d1883122082),(526,p 0x294a0a1082)] ?_
  decide +kernel

theorem step79213 : Forces 13 101 10 [1,0,8,0,7,3,0,0,5,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728d10830e1882)] ?_
  decide +kernel

theorem step37623 : Forces 13 101 9 [1,0,8,0,7,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step79208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79209⟩, True.intro⟩, step79210⟩, True.intro⟩, True.intro⟩, step79211⟩, step79212⟩, True.intro⟩, step79213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37624 : Forces 13 101 9 [1,0,0,8,7,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x32629265524e612728839079a3082),(545,p 0x32629265324e61272873906962882),(546,p 0x1931492688e730739448e1882),(818,p 0xa1082)] ?_
  decide +kernel

theorem step37625 : Forces 13 101 9 [1,0,0,0,7,3,8,0,5,0,4,2] [] Required := by
  refine priced 80 [(1,p 0x32629264c41c620c2d052679e3882),(3,p 0x32629254941c4a0c21051e6922082),(7,p 0x193149264a0e21061e48e1882),(11,p 0x38a1082)] ?_
  decide +kernel

theorem step37626 : Forces 13 101 9 [1,0,0,0,7,3,0,8,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482649cc24e51e6922082),(1,p 0x294a1238a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step37627 : Forces 13 101 9 [1,0,0,0,7,3,0,0,5,8,4,2] [] Required := by
  refine priced 10001 [(19,p 0xcb259cc28e52679e3882),(114,p 0xca649cc20e51e7962882),(492,p 0xca649cc20e51e5962882),(227,p 0x9a239cc1ce51a58e1882),(890,p 0x4d11ce61638e1882),(228,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step16894 : Forces 13 101 8 [1,0,0,0,7,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step37621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37622⟩, step37623⟩, step37624⟩, True.intro⟩, True.intro⟩, step37625⟩, step37626⟩, True.intro⟩, step37627⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
