import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38348 : Forces 13 101 9 [1,5,0,0,0,0,3,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step141083 : Forces 13 101 11 [1,5,8,0,0,0,3,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step218729 : Forces 13 101 12 [1,5,8,10,0,0,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step311864 : Forces 13 101 13 [1,5,8,10,11,0,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311865 : Forces 13 101 13 [1,5,8,10,11,12,3,0,4,0,7,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step311866 : Forces 13 101 13 [1,5,8,10,11,0,3,12,4,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x5ca524398c),(1667,p 0x398c)] ?_
  decide +kernel

theorem step311867 : Forces 13 101 13 [1,5,8,10,11,0,3,0,4,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step218730 : Forces 13 101 12 [1,5,8,10,11,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311865⟩, True.intro⟩, step311866⟩, True.intro⟩, step311867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218731 : Forces 13 101 12 [1,5,8,10,0,11,3,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218732 : Forces 13 101 12 [1,5,8,10,0,0,3,11,4,0,7,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step218733 : Forces 13 101 12 [1,5,8,10,0,0,3,0,4,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step141084 : Forces 13 101 11 [1,5,8,10,0,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218730⟩, step218731⟩, True.intro⟩, step218732⟩, True.intro⟩, step218733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218734 : Forces 13 101 12 [1,5,8,0,10,0,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311868 : Forces 13 101 13 [1,5,8,11,10,0,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311869 : Forces 13 101 13 [1,5,8,11,10,12,3,0,4,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step311870 : Forces 13 101 13 [1,5,8,11,10,0,3,12,4,0,7,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step311871 : Forces 13 101 13 [1,5,8,11,10,0,3,0,4,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step218735 : Forces 13 101 12 [1,5,8,11,10,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311869⟩, True.intro⟩, step311870⟩, True.intro⟩, step311871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218736 : Forces 13 101 12 [1,5,8,0,10,11,3,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218737 : Forces 13 101 12 [1,5,8,0,10,0,3,11,4,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step218738 : Forces 13 101 12 [1,5,8,0,10,0,3,0,4,11,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step141085 : Forces 13 101 11 [1,5,8,0,10,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218735⟩, True.intro⟩, step218736⟩, True.intro⟩, step218737⟩, True.intro⟩, step218738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141086 : Forces 13 101 11 [1,5,8,0,0,10,3,0,4,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step141087 : Forces 13 101 11 [1,5,8,0,0,0,3,10,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step141088 : Forces 13 101 11 [1,5,8,0,0,0,3,0,4,10,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step80412 : Forces 13 101 10 [1,5,8,0,0,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step141083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141084⟩, step141085⟩, step141086⟩, True.intro⟩, step141087⟩, True.intro⟩, step141088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38349 : Forces 13 101 9 [1,5,8,0,0,0,3,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80412
  decide +kernel

theorem step141089 : Forces 13 101 11 [1,5,0,8,0,0,3,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218739 : Forces 13 101 12 [1,5,10,8,0,0,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step218740 : Forces 13 101 12 [1,5,10,8,11,0,3,0,4,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step311872 : Forces 13 101 13 [1,5,10,8,0,11,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step311873 : Forces 13 101 13 [1,5,10,8,12,11,3,0,4,0,7,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step311874 : Forces 13 101 13 [1,5,10,8,0,11,3,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311875 : Forces 13 101 13 [1,5,10,8,0,11,3,0,4,12,7,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step218741 : Forces 13 101 12 [1,5,10,8,0,11,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311873⟩, True.intro⟩, True.intro⟩, step311874⟩, True.intro⟩, step311875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218742 : Forces 13 101 12 [1,5,10,8,0,0,3,11,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step218743 : Forces 13 101 12 [1,5,10,8,0,0,3,0,4,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step141090 : Forces 13 101 11 [1,5,10,8,0,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218740⟩, step218741⟩, True.intro⟩, step218742⟩, True.intro⟩, step218743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218744 : Forces 13 101 12 [1,5,0,8,10,0,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218745 : Forces 13 101 12 [1,5,11,8,10,0,3,0,4,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x1931492a520e4c73143988)] ?_
  decide +kernel

theorem step311876 : Forces 13 101 13 [1,5,0,8,10,11,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311877 : Forces 13 101 13 [1,5,12,8,10,11,3,0,4,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step311878 : Forces 13 101 13 [1,5,0,8,10,11,3,12,4,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step311879 : Forces 13 101 13 [1,5,0,8,10,11,3,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step218746 : Forces 13 101 12 [1,5,0,8,10,11,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311878⟩, True.intro⟩, step311879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218747 : Forces 13 101 12 [1,5,0,8,10,0,3,11,4,0,7,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step218748 : Forces 13 101 12 [1,5,0,8,10,0,3,0,4,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step141091 : Forces 13 101 11 [1,5,0,8,10,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218745⟩, True.intro⟩, True.intro⟩, step218746⟩, True.intro⟩, step218747⟩, True.intro⟩, step218748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218749 : Forces 13 101 12 [1,5,0,8,0,10,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step311880 : Forces 13 101 13 [1,5,11,8,0,10,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step311881 : Forces 13 101 13 [1,5,11,8,12,10,3,0,4,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step311882 : Forces 13 101 13 [1,5,11,8,0,10,3,12,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step311883 : Forces 13 101 13 [1,5,11,8,0,10,3,0,4,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step218750 : Forces 13 101 12 [1,5,11,8,0,10,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311881⟩, True.intro⟩, True.intro⟩, step311882⟩, True.intro⟩, step311883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311884 : Forces 13 101 13 [1,5,0,8,11,10,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311885 : Forces 13 101 13 [1,5,12,8,11,10,3,0,4,0,7,2] [] Required := by
  refine priced 9999 [(1304,p 0x3262924c941c4a0c),(435,p 0x325a924c941c420c)] ?_
  decide +kernel

theorem step311886 : Forces 13 101 13 [1,5,0,8,11,10,3,12,4,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step311887 : Forces 13 101 13 [1,5,0,8,11,10,3,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step218751 : Forces 13 101 12 [1,5,0,8,11,10,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311886⟩, True.intro⟩, step311887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311888 : Forces 13 101 13 [1,5,0,8,0,10,3,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step311889 : Forces 13 101 13 [1,5,12,8,0,10,3,11,4,0,7,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step311890 : Forces 13 101 13 [1,5,0,8,12,10,3,11,4,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step311891 : Forces 13 101 13 [1,5,0,8,0,10,3,11,4,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step218752 : Forces 13 101 12 [1,5,0,8,0,10,3,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step311888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311889⟩, True.intro⟩, step311890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311892 : Forces 13 101 13 [1,5,0,8,0,10,3,0,4,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311893 : Forces 13 101 13 [1,5,12,8,0,10,3,0,4,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step311894 : Forces 13 101 13 [1,5,0,8,12,10,3,0,4,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step311895 : Forces 13 101 13 [1,5,0,8,0,10,3,12,4,11,7,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step218753 : Forces 13 101 12 [1,5,0,8,0,10,3,0,4,11,7,2] [] Required := by
  refine splitGap ?_ step311892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311893⟩, True.intro⟩, step311894⟩, True.intro⟩, True.intro⟩, step311895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141092 : Forces 13 101 11 [1,5,0,8,0,10,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218750⟩, True.intro⟩, step218751⟩, True.intro⟩, True.intro⟩, step218752⟩, True.intro⟩, step218753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218754 : Forces 13 101 12 [1,5,0,8,0,0,3,10,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step218755 : Forces 13 101 12 [1,5,11,8,0,0,3,10,4,0,7,2] [] Required := by
  refine collision 0 3 6 9 17 ?_
  decide +kernel

theorem step311896 : Forces 13 101 13 [1,5,0,8,11,0,3,10,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step311897 : Forces 13 101 13 [1,5,12,8,11,0,3,10,4,0,7,2] [] Required := by
  refine collision 1 3 6 9 17 ?_
  decide +kernel

theorem step311898 : Forces 13 101 13 [1,5,0,8,11,12,3,10,4,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e3c518828c2),(323,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step311899 : Forces 13 101 13 [1,5,0,8,11,0,3,10,4,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step218756 : Forces 13 101 12 [1,5,0,8,11,0,3,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step311896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311897⟩, True.intro⟩, True.intro⟩, step311898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218757 : Forces 13 101 12 [1,5,0,8,0,11,3,10,4,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step218758 : Forces 13 101 12 [1,5,0,8,0,0,3,10,4,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step141093 : Forces 13 101 11 [1,5,0,8,0,0,3,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step218754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218755⟩, True.intro⟩, step218756⟩, step218757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218759 : Forces 13 101 12 [1,5,0,8,0,0,3,0,4,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218760 : Forces 13 101 12 [1,5,11,8,0,0,3,0,4,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step218761 : Forces 13 101 12 [1,5,0,8,11,0,3,0,4,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step218762 : Forces 13 101 12 [1,5,0,8,0,11,3,0,4,10,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step218763 : Forces 13 101 12 [1,5,0,8,0,0,3,11,4,10,7,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step141094 : Forces 13 101 11 [1,5,0,8,0,0,3,0,4,10,7,2] [] Required := by
  refine splitGap ?_ step218759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218760⟩, True.intro⟩, step218761⟩, step218762⟩, True.intro⟩, step218763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80413 : Forces 13 101 10 [1,5,0,8,0,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step141089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141090⟩, True.intro⟩, step141091⟩, step141092⟩, True.intro⟩, step141093⟩, True.intro⟩, step141094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38350 : Forces 13 101 9 [1,5,0,8,0,0,3,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80413
  decide +kernel

theorem step141095 : Forces 13 101 11 [1,5,0,0,8,0,3,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218764 : Forces 13 101 12 [1,5,10,0,8,0,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step311900 : Forces 13 101 13 [1,5,10,11,8,0,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311901 : Forces 13 101 13 [1,5,10,11,8,12,3,0,4,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step311902 : Forces 13 101 13 [1,5,10,11,8,0,3,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311903 : Forces 13 101 13 [1,5,10,11,8,0,3,0,4,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step218765 : Forces 13 101 12 [1,5,10,11,8,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311901⟩, True.intro⟩, step311902⟩, True.intro⟩, step311903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311904 : Forces 13 101 13 [1,5,10,0,8,11,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step311905 : Forces 13 101 13 [1,5,10,12,8,11,3,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step311906 : Forces 13 101 13 [1,5,10,0,8,11,3,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311907 : Forces 13 101 13 [1,5,10,0,8,11,3,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step218766 : Forces 13 101 12 [1,5,10,0,8,11,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311906⟩, True.intro⟩, step311907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218767 : Forces 13 101 12 [1,5,10,0,8,0,3,11,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step218768 : Forces 13 101 12 [1,5,10,0,8,0,3,0,4,11,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step141096 : Forces 13 101 11 [1,5,10,0,8,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218765⟩, True.intro⟩, step218766⟩, True.intro⟩, step218767⟩, True.intro⟩, step218768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218769 : Forces 13 101 12 [1,5,0,10,8,0,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311908 : Forces 13 101 13 [1,5,11,10,8,0,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step311909 : Forces 13 101 13 [1,5,11,10,8,12,3,0,4,0,7,2] [] Required := by
  refine priced 9999 [(1304,p 0x3262924c941c4a0c),(435,p 0x325a924c941c420c)] ?_
  decide +kernel

theorem step311910 : Forces 13 101 13 [1,5,11,10,8,0,3,12,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step311911 : Forces 13 101 13 [1,5,11,10,8,0,3,0,4,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step218770 : Forces 13 101 12 [1,5,11,10,8,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311909⟩, True.intro⟩, step311910⟩, True.intro⟩, step311911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311912 : Forces 13 101 13 [1,5,0,10,8,11,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311913 : Forces 13 101 13 [1,5,12,10,8,11,3,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step311914 : Forces 13 101 13 [1,5,0,10,8,11,3,12,4,0,7,2] [] Required := by
  refine collision 4 6 6 9 19 ?_
  decide +kernel

theorem step311915 : Forces 13 101 13 [1,5,0,10,8,11,3,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step218771 : Forces 13 101 12 [1,5,0,10,8,11,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311914⟩, True.intro⟩, step311915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218772 : Forces 13 101 12 [1,5,0,10,8,0,3,11,4,0,7,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step218773 : Forces 13 101 12 [1,5,0,10,8,0,3,0,4,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step141097 : Forces 13 101 11 [1,5,0,10,8,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218770⟩, True.intro⟩, True.intro⟩, step218771⟩, True.intro⟩, step218772⟩, True.intro⟩, step218773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218774 : Forces 13 101 12 [1,5,0,0,8,10,3,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step311916 : Forces 13 101 13 [1,5,11,0,8,10,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step311917 : Forces 13 101 13 [1,5,11,12,8,10,3,0,4,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step311918 : Forces 13 101 13 [1,5,11,0,8,10,3,12,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step311919 : Forces 13 101 13 [1,5,11,0,8,10,3,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step218775 : Forces 13 101 12 [1,5,11,0,8,10,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311918⟩, True.intro⟩, step311919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311920 : Forces 13 101 13 [1,5,0,11,8,10,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311921 : Forces 13 101 13 [1,5,12,11,8,10,3,0,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step311922 : Forces 13 101 13 [1,5,0,11,8,10,3,12,4,0,7,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step311923 : Forces 13 101 13 [1,5,0,11,8,10,3,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step218776 : Forces 13 101 12 [1,5,0,11,8,10,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311922⟩, True.intro⟩, step311923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218777 : Forces 13 101 12 [1,5,0,0,8,10,3,11,4,0,7,2] [] Required := by
  refine collision 4 6 6 9 18 ?_
  decide +kernel

theorem step218778 : Forces 13 101 12 [1,5,0,0,8,10,3,0,4,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step141098 : Forces 13 101 11 [1,5,0,0,8,10,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step218774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218775⟩, step218776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218777⟩, True.intro⟩, step218778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141099 : Forces 13 101 11 [1,5,0,0,8,0,3,10,4,0,7,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c992628f2c518828c2),(455,p 0xe630b1c318818c2)] ?_
  decide +kernel

theorem step141100 : Forces 13 101 11 [1,5,0,0,8,0,3,0,4,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step80414 : Forces 13 101 10 [1,5,0,0,8,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step141095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141096⟩, step141097⟩, True.intro⟩, step141098⟩, True.intro⟩, step141099⟩, True.intro⟩, step141100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38351 : Forces 13 101 9 [1,5,0,0,8,0,3,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80414
  decide +kernel

theorem step141101 : Forces 13 101 11 [1,5,0,0,0,8,3,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step311924 : Forces 13 101 13 [1,5,10,0,0,8,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step383020 : Forces 13 101 14 [1,5,10,12,0,8,3,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step421528 : Forces 13 101 15 [1,5,10,12,13,8,3,0,4,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421529 : Forces 13 101 15 [1,5,10,12,13,8,3,14,4,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step421530 : Forces 13 101 15 [1,5,10,12,13,8,3,0,4,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step383021 : Forces 13 101 14 [1,5,10,12,13,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step421528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421529⟩, True.intro⟩, step421530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383022 : Forces 13 101 14 [1,5,10,12,0,8,3,13,4,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step383023 : Forces 13 101 14 [1,5,10,12,0,8,3,0,4,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step311925 : Forces 13 101 13 [1,5,10,12,0,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step383020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383021⟩, True.intro⟩, True.intro⟩, step383022⟩, True.intro⟩, step383023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383024 : Forces 13 101 14 [1,5,10,0,12,8,3,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383025 : Forces 13 101 14 [1,5,10,13,12,8,3,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step383026 : Forces 13 101 14 [1,5,10,0,12,8,3,13,4,0,7,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step383027 : Forces 13 101 14 [1,5,10,0,12,8,3,0,4,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step311926 : Forces 13 101 13 [1,5,10,0,12,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step383024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383026⟩, True.intro⟩, step383027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311927 : Forces 13 101 13 [1,5,10,0,0,8,3,12,4,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step311928 : Forces 13 101 13 [1,5,10,0,0,8,3,0,4,12,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step218779 : Forces 13 101 12 [1,5,10,0,0,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311925⟩, step311926⟩, True.intro⟩, True.intro⟩, step311927⟩, True.intro⟩, step311928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141102 : Forces 13 101 11 [1,5,10,0,0,8,3,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step218779
  decide +kernel

theorem step311929 : Forces 13 101 13 [1,5,0,10,0,8,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step383028 : Forces 13 101 14 [1,5,12,10,0,8,3,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383029 : Forces 13 101 14 [1,5,12,10,13,8,3,0,4,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step383030 : Forces 13 101 14 [1,5,12,10,0,8,3,13,4,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step383031 : Forces 13 101 14 [1,5,12,10,0,8,3,0,4,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step311930 : Forces 13 101 13 [1,5,12,10,0,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step383028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383029⟩, True.intro⟩, True.intro⟩, step383030⟩, True.intro⟩, step383031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383032 : Forces 13 101 14 [1,5,0,10,12,8,3,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383033 : Forces 13 101 14 [1,5,13,10,12,8,3,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step383034 : Forces 13 101 14 [1,5,0,10,12,8,3,13,4,0,7,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step383035 : Forces 13 101 14 [1,5,0,10,12,8,3,0,4,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step311931 : Forces 13 101 13 [1,5,0,10,12,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step383032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383034⟩, True.intro⟩, step383035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311932 : Forces 13 101 13 [1,5,0,10,0,8,3,12,4,0,7,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step383036 : Forces 13 101 14 [1,5,0,10,0,8,3,0,4,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step383037 : Forces 13 101 14 [1,5,13,10,0,8,3,0,4,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step383038 : Forces 13 101 14 [1,5,0,10,13,8,3,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step383039 : Forces 13 101 14 [1,5,0,10,0,8,3,13,4,12,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step311933 : Forces 13 101 13 [1,5,0,10,0,8,3,0,4,12,7,2] [] Required := by
  refine splitGap ?_ step383036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383037⟩, True.intro⟩, step383038⟩, True.intro⟩, True.intro⟩, step383039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218780 : Forces 13 101 12 [1,5,0,10,0,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311930⟩, True.intro⟩, step311931⟩, True.intro⟩, True.intro⟩, step311932⟩, True.intro⟩, step311933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141103 : Forces 13 101 11 [1,5,0,10,0,8,3,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step218780
  decide +kernel

theorem step311934 : Forces 13 101 13 [1,5,0,0,10,8,3,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step311935 : Forces 13 101 13 [1,5,12,0,10,8,3,0,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step383040 : Forces 13 101 14 [1,5,0,12,10,8,3,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383041 : Forces 13 101 14 [1,5,13,12,10,8,3,0,4,0,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step383042 : Forces 13 101 14 [1,5,0,12,10,8,3,13,4,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step383043 : Forces 13 101 14 [1,5,0,12,10,8,3,0,4,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step311936 : Forces 13 101 13 [1,5,0,12,10,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step383040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383042⟩, True.intro⟩, step383043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311937 : Forces 13 101 13 [1,5,0,0,10,8,3,12,4,0,7,2] [] Required := by
  refine priced 10005 [(536,p 0xc98a48c520628e314614a2933c718838c2),(357,p 0xc94a4891c318818c2)] ?_
  decide +kernel

theorem step311938 : Forces 13 101 13 [1,5,0,0,10,8,3,0,4,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step218781 : Forces 13 101 12 [1,5,0,0,10,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step311934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311935⟩, step311936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311937⟩, True.intro⟩, step311938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141104 : Forces 13 101 11 [1,5,0,0,10,8,3,0,4,0,7,2] [] Required := by
  refine advance 5 7 ?_ step218781
  decide +kernel

theorem step141105 : Forces 13 101 11 [1,5,0,0,0,8,3,10,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x3262923cd24418820c2),(1,p 0x3252923cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step141106 : Forces 13 101 11 [1,5,0,0,0,8,3,0,4,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cf24418820c2),(1,p 0x26420e3cb24318818c2)] ?_
  decide +kernel

theorem step80415 : Forces 13 101 10 [1,5,0,0,0,8,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step141101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141102⟩, step141103⟩, step141104⟩, True.intro⟩, True.intro⟩, step141105⟩, True.intro⟩, step141106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38352 : Forces 13 101 9 [1,5,0,0,0,8,3,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80415
  decide +kernel

theorem step38353 : Forces 13 101 9 [1,5,0,0,0,0,3,8,4,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf2c518828c2),(769,p 0x14a50f2c91c318818c2),(770,p 0x1a59218c6),(769,p 0x2108)] ?_
  decide +kernel

theorem step38354 : Forces 13 101 9 [1,5,0,0,0,0,3,0,4,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step17204 : Forces 13 101 8 [1,5,0,0,0,0,3,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step38348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38349⟩, step38350⟩, step38351⟩, step38352⟩, True.intro⟩, step38353⟩, True.intro⟩, step38354⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
