import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35304 : Forces 13 101 9 [1,0,0,3,0,5,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step135059 : Forces 13 101 11 [1,8,0,3,0,5,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211407 : Forces 13 101 12 [1,8,10,3,0,5,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step211408 : Forces 13 101 12 [1,8,10,3,11,5,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step303942 : Forces 13 101 13 [1,8,10,3,0,5,11,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step303943 : Forces 13 101 13 [1,8,10,3,12,5,11,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step303944 : Forces 13 101 13 [1,8,10,3,0,5,11,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step303945 : Forces 13 101 13 [1,8,10,3,0,5,11,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step211409 : Forces 13 101 12 [1,8,10,3,0,5,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step303942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303943⟩, True.intro⟩, True.intro⟩, step303944⟩, True.intro⟩, step303945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211410 : Forces 13 101 12 [1,8,10,3,0,5,0,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step211411 : Forces 13 101 12 [1,8,10,3,0,5,0,0,7,11,4,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step135060 : Forces 13 101 11 [1,8,10,3,0,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step211407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211408⟩, True.intro⟩, step211409⟩, step211410⟩, True.intro⟩, step211411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211412 : Forces 13 101 12 [1,8,0,3,10,5,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211413 : Forces 13 101 12 [1,8,11,3,10,5,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step303946 : Forces 13 101 13 [1,8,0,3,10,5,11,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303947 : Forces 13 101 13 [1,8,12,3,10,5,11,0,7,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step303948 : Forces 13 101 13 [1,8,0,3,10,5,11,12,7,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step303949 : Forces 13 101 13 [1,8,0,3,10,5,11,0,7,12,4,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step211414 : Forces 13 101 12 [1,8,0,3,10,5,11,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step303946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303948⟩, True.intro⟩, step303949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211415 : Forces 13 101 12 [1,8,0,3,10,5,0,11,7,0,4,2] [] Required := by
  refine collision 3 6 7 9 18 ?_
  decide +kernel

theorem step211416 : Forces 13 101 12 [1,8,0,3,10,5,0,0,7,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step135061 : Forces 13 101 11 [1,8,0,3,10,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step211412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211414⟩, step211415⟩, True.intro⟩, step211416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211417 : Forces 13 101 12 [1,8,0,3,0,5,10,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step303950 : Forces 13 101 13 [1,8,11,3,0,5,10,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step303951 : Forces 13 101 13 [1,8,11,3,12,5,10,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step303952 : Forces 13 101 13 [1,8,11,3,0,5,10,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step303953 : Forces 13 101 13 [1,8,11,3,0,5,10,0,7,12,4,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step211418 : Forces 13 101 12 [1,8,11,3,0,5,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step303950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303951⟩, True.intro⟩, True.intro⟩, step303952⟩, True.intro⟩, step303953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303954 : Forces 13 101 13 [1,8,0,3,11,5,10,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303955 : Forces 13 101 13 [1,8,12,3,11,5,10,0,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step303956 : Forces 13 101 13 [1,8,0,3,11,5,10,12,7,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step303957 : Forces 13 101 13 [1,8,0,3,11,5,10,0,7,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step211419 : Forces 13 101 12 [1,8,0,3,11,5,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step303954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303956⟩, True.intro⟩, step303957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303958 : Forces 13 101 13 [1,8,0,3,0,5,10,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303959 : Forces 13 101 13 [1,8,12,3,0,5,10,11,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step303960 : Forces 13 101 13 [1,8,0,3,12,5,10,11,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step303961 : Forces 13 101 13 [1,8,0,3,0,5,10,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step211420 : Forces 13 101 12 [1,8,0,3,0,5,10,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step303958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303959⟩, True.intro⟩, step303960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211421 : Forces 13 101 12 [1,8,0,3,0,5,10,0,7,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135062 : Forces 13 101 11 [1,8,0,3,0,5,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step211417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211418⟩, True.intro⟩, step211419⟩, True.intro⟩, True.intro⟩, step211420⟩, True.intro⟩, step211421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211422 : Forces 13 101 12 [1,8,0,3,0,5,0,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303962 : Forces 13 101 13 [1,8,11,3,0,5,0,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step303963 : Forces 13 101 13 [1,8,11,3,12,5,0,10,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step303964 : Forces 13 101 13 [1,8,11,3,0,5,12,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step303965 : Forces 13 101 13 [1,8,11,3,0,5,0,10,7,12,4,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step211423 : Forces 13 101 12 [1,8,11,3,0,5,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step303962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303963⟩, True.intro⟩, step303964⟩, True.intro⟩, True.intro⟩, step303965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303966 : Forces 13 101 13 [1,8,0,3,11,5,0,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step303967 : Forces 13 101 13 [1,8,12,3,11,5,0,10,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step303968 : Forces 13 101 13 [1,8,0,3,11,5,12,10,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step303969 : Forces 13 101 13 [1,8,0,3,11,5,0,10,7,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step211424 : Forces 13 101 12 [1,8,0,3,11,5,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step303966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303968⟩, True.intro⟩, True.intro⟩, step303969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303970 : Forces 13 101 13 [1,8,0,3,0,5,11,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303971 : Forces 13 101 13 [1,8,12,3,0,5,11,10,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step303972 : Forces 13 101 13 [1,8,0,3,12,5,11,10,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step303973 : Forces 13 101 13 [1,8,0,3,0,5,11,10,7,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211425 : Forces 13 101 12 [1,8,0,3,0,5,11,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step303970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303971⟩, True.intro⟩, step303972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211426 : Forces 13 101 12 [1,8,0,3,0,5,0,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135063 : Forces 13 101 11 [1,8,0,3,0,5,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step211422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211423⟩, True.intro⟩, step211424⟩, True.intro⟩, step211425⟩, True.intro⟩, True.intro⟩, step211426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211427 : Forces 13 101 12 [1,8,0,3,0,5,0,0,7,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211428 : Forces 13 101 12 [1,8,11,3,0,5,0,0,7,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211429 : Forces 13 101 12 [1,8,0,3,11,5,0,0,7,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step211430 : Forces 13 101 12 [1,8,0,3,0,5,11,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step211431 : Forces 13 101 12 [1,8,0,3,0,5,0,11,7,10,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step135064 : Forces 13 101 11 [1,8,0,3,0,5,0,0,7,10,4,2] [] Required := by
  refine splitGap ?_ step211427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211428⟩, True.intro⟩, step211429⟩, True.intro⟩, step211430⟩, step211431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75197 : Forces 13 101 10 [1,8,0,3,0,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step135059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135060⟩, True.intro⟩, step135061⟩, True.intro⟩, step135062⟩, step135063⟩, True.intro⟩, step135064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35305 : Forces 13 101 9 [1,8,0,3,0,5,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75197
  decide +kernel

theorem step35306 : Forces 13 101 9 [1,0,8,3,0,5,0,0,7,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x32629255324e61e394818a3122082),(715,p 0x32629255320e61a314818a3122082),(714,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step35307 : Forces 13 101 9 [1,0,0,3,8,5,0,0,7,0,4,2] [] Required := by
  refine priced 10001 [(769,p 0x32629265324e61072883906962882),(257,p 0x3262924d320e60e72873905922082),(256,p 0xc98a4913c739848a1082)] ?_
  decide +kernel

theorem step35308 : Forces 13 101 9 [1,0,0,3,0,5,8,0,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step75198 : Forces 13 101 10 [1,0,0,3,0,5,0,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step211432 : Forces 13 101 12 [1,9,0,3,0,5,0,8,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303974 : Forces 13 101 13 [1,9,11,3,0,5,0,8,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step303975 : Forces 13 101 13 [1,9,11,3,12,5,0,8,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303976 : Forces 13 101 13 [1,9,11,3,0,5,12,8,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step303977 : Forces 13 101 13 [1,9,11,3,0,5,0,8,7,12,4,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step211433 : Forces 13 101 12 [1,9,11,3,0,5,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step303974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303975⟩, True.intro⟩, step303976⟩, True.intro⟩, True.intro⟩, step303977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211434 : Forces 13 101 12 [1,9,0,3,11,5,0,8,7,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520c96730939449c834618830c2),(1,p 0xc98a48c520992730839439c834518828c2),(2,p 0xc98a48c520992730739439c834518828c2),(1,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step303978 : Forces 13 101 13 [1,9,0,3,0,5,11,8,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303979 : Forces 13 101 13 [1,9,12,3,0,5,11,8,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step303980 : Forces 13 101 13 [1,9,0,3,12,5,11,8,7,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303981 : Forces 13 101 13 [1,9,0,3,0,5,11,8,7,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step211435 : Forces 13 101 12 [1,9,0,3,0,5,11,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step303978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303979⟩, True.intro⟩, step303980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211436 : Forces 13 101 12 [1,9,0,3,0,5,0,8,7,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135065 : Forces 13 101 11 [1,9,0,3,0,5,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step211432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211433⟩, True.intro⟩, step211434⟩, True.intro⟩, step211435⟩, True.intro⟩, True.intro⟩, step211436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75199 : Forces 13 101 10 [1,9,0,3,0,5,0,8,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135065
  decide +kernel

theorem step75200 : Forces 13 101 10 [1,0,9,3,0,5,0,8,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step75201 : Forces 13 101 10 [1,0,0,3,9,5,0,8,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step75202 : Forces 13 101 10 [1,0,0,3,0,5,9,8,7,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75203 : Forces 13 101 10 [1,0,0,3,0,5,0,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step35309 : Forces 13 101 9 [1,0,0,3,0,5,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step75198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75199⟩, step75200⟩, True.intro⟩, step75201⟩, True.intro⟩, step75202⟩, True.intro⟩, True.intro⟩, step75203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35310 : Forces 13 101 9 [1,0,0,3,0,5,0,0,7,8,4,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15798 : Forces 13 101 8 [1,0,0,3,0,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step35304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35305⟩, step35306⟩, True.intro⟩, step35307⟩, True.intro⟩, step35308⟩, step35309⟩, True.intro⟩, step35310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35311 : Forces 13 101 9 [1,0,0,3,0,5,0,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step135066 : Forces 13 101 11 [1,8,0,3,0,5,0,0,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135067 : Forces 13 101 11 [1,8,10,3,0,5,0,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step135068 : Forces 13 101 11 [1,8,0,3,10,5,0,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step303982 : Forces 13 101 13 [1,8,0,3,0,5,10,0,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step303983 : Forces 13 101 13 [1,8,12,3,0,5,10,0,0,7,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step303984 : Forces 13 101 13 [1,8,0,3,12,5,10,0,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step418375 : Forces 13 101 15 [1,8,0,3,0,5,10,12,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418376 : Forces 13 101 15 [1,8,14,3,0,5,10,12,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step418377 : Forces 13 101 15 [1,8,0,3,14,5,10,12,0,7,4,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step418378 : Forces 13 101 15 [1,8,0,3,0,5,10,12,14,7,4,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step377342 : Forces 13 101 14 [1,8,0,3,0,5,10,12,0,7,4,2] [] Required := by
  refine splitGap ?_ step418375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418376⟩, True.intro⟩, step418377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303985 : Forces 13 101 13 [1,8,0,3,0,5,10,12,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377342
  decide +kernel

theorem step418379 : Forces 13 101 15 [1,8,0,3,0,5,10,0,12,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step418380 : Forces 13 101 15 [1,8,14,3,0,5,10,0,12,7,4,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step418381 : Forces 13 101 15 [1,8,0,3,14,5,10,0,12,7,4,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step446664 : Forces 13 101 17 [1,8,0,3,0,5,10,14,12,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step446665 : Forces 13 101 17 [1,8,16,3,0,5,10,14,12,7,4,2] [] Required := by
  refine collision 0 3 8 12 25 ?_
  decide +kernel

theorem step446666 : Forces 13 101 17 [1,8,0,3,16,5,10,14,12,7,4,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step438578 : Forces 13 101 16 [1,8,0,3,0,5,10,14,12,7,4,2] [] Required := by
  refine splitGap ?_ step446664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446665⟩, True.intro⟩, step446666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418382 : Forces 13 101 15 [1,8,0,3,0,5,10,14,12,7,4,2] [] Required := by
  refine advance 5 7 ?_ step438578
  decide +kernel

theorem step377343 : Forces 13 101 14 [1,8,0,3,0,5,10,0,12,7,4,2] [] Required := by
  refine splitGap ?_ step418379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418380⟩, True.intro⟩, step418381⟩, True.intro⟩, True.intro⟩, step418382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303986 : Forces 13 101 13 [1,8,0,3,0,5,10,0,12,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377343
  decide +kernel

theorem step211437 : Forces 13 101 12 [1,8,0,3,0,5,10,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step303982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303983⟩, True.intro⟩, step303984⟩, True.intro⟩, True.intro⟩, step303985⟩, step303986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135069 : Forces 13 101 11 [1,8,0,3,0,5,10,0,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211437
  decide +kernel

theorem step303987 : Forces 13 101 13 [1,8,0,3,0,5,0,10,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303988 : Forces 13 101 13 [1,8,12,3,0,5,0,10,0,7,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418383 : Forces 13 101 15 [1,8,0,3,12,5,0,10,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418384 : Forces 13 101 15 [1,8,14,3,12,5,0,10,0,7,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step446667 : Forces 13 101 17 [1,8,0,3,12,5,14,10,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446668 : Forces 13 101 17 [1,8,16,3,12,5,14,10,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 24 ?_
  decide +kernel

theorem step446669 : Forces 13 101 17 [1,8,0,3,12,5,14,10,16,7,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step438579 : Forces 13 101 16 [1,8,0,3,12,5,14,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step446667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418385 : Forces 13 101 15 [1,8,0,3,12,5,14,10,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step438579
  decide +kernel

theorem step446670 : Forces 13 101 17 [1,8,0,3,12,5,0,10,14,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446671 : Forces 13 101 17 [1,8,16,3,12,5,0,10,14,7,4,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step446672 : Forces 13 101 17 [1,8,0,3,12,5,16,10,14,7,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step438580 : Forces 13 101 16 [1,8,0,3,12,5,0,10,14,7,4,2] [] Required := by
  refine splitGap ?_ step446670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418386 : Forces 13 101 15 [1,8,0,3,12,5,0,10,14,7,4,2] [] Required := by
  refine advance 3 5 ?_ step438580
  decide +kernel

theorem step377344 : Forces 13 101 14 [1,8,0,3,12,5,0,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step418383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418385⟩, True.intro⟩, step418386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303989 : Forces 13 101 13 [1,8,0,3,12,5,0,10,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377344
  decide +kernel

theorem step418387 : Forces 13 101 15 [1,8,0,3,0,5,12,10,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418388 : Forces 13 101 15 [1,8,14,3,0,5,12,10,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step418389 : Forces 13 101 15 [1,8,0,3,14,5,12,10,0,7,4,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step418390 : Forces 13 101 15 [1,8,0,3,0,5,12,10,14,7,4,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step377345 : Forces 13 101 14 [1,8,0,3,0,5,12,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step418387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418388⟩, True.intro⟩, step418389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303990 : Forces 13 101 13 [1,8,0,3,0,5,12,10,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377345
  decide +kernel

theorem step303991 : Forces 13 101 13 [1,8,0,3,0,5,0,10,12,7,4,2] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step211438 : Forces 13 101 12 [1,8,0,3,0,5,0,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step303987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303988⟩, True.intro⟩, step303989⟩, True.intro⟩, step303990⟩, True.intro⟩, step303991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135070 : Forces 13 101 11 [1,8,0,3,0,5,0,10,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211438
  decide +kernel

theorem step135071 : Forces 13 101 11 [1,8,0,3,0,5,0,0,10,7,4,2] [] Required := by
  refine priced 10001 [(909,p 0x65320e61e39482c418820c2),(455,p 0x4d11ce61a314824418820c2),(454,p 0x9a239cc34629020c6),(909,p 0x39ce)] ?_
  decide +kernel

theorem step75204 : Forces 13 101 10 [1,8,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step135066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135067⟩, True.intro⟩, step135068⟩, True.intro⟩, step135069⟩, step135070⟩, step135071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35312 : Forces 13 101 9 [1,8,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step75204
  decide +kernel

theorem step35313 : Forces 13 101 9 [1,0,8,3,0,5,0,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step35314 : Forces 13 101 9 [1,0,0,3,8,5,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step35315 : Forces 13 101 9 [1,0,0,3,0,5,8,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step75205 : Forces 13 101 10 [1,0,0,3,0,5,0,8,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step303992 : Forces 13 101 13 [1,9,0,3,0,5,0,8,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303993 : Forces 13 101 13 [1,9,12,3,0,5,0,8,0,7,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step418391 : Forces 13 101 15 [1,9,0,3,12,5,0,8,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418392 : Forces 13 101 15 [1,9,14,3,12,5,0,8,0,7,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step446673 : Forces 13 101 17 [1,9,0,3,12,5,14,8,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446674 : Forces 13 101 17 [1,9,16,3,12,5,14,8,0,7,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step446675 : Forces 13 101 17 [1,9,0,3,12,5,14,8,16,7,4,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step438581 : Forces 13 101 16 [1,9,0,3,12,5,14,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step446673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418393 : Forces 13 101 15 [1,9,0,3,12,5,14,8,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step438581
  decide +kernel

theorem step446676 : Forces 13 101 17 [1,9,0,3,12,5,0,8,14,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446677 : Forces 13 101 17 [1,9,16,3,12,5,0,8,14,7,4,2] [] Required := by
  refine collision 1 3 8 11 25 ?_
  decide +kernel

theorem step446678 : Forces 13 101 17 [1,9,0,3,12,5,16,8,14,7,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step438582 : Forces 13 101 16 [1,9,0,3,12,5,0,8,14,7,4,2] [] Required := by
  refine splitGap ?_ step446676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418394 : Forces 13 101 15 [1,9,0,3,12,5,0,8,14,7,4,2] [] Required := by
  refine advance 3 5 ?_ step438582
  decide +kernel

theorem step377346 : Forces 13 101 14 [1,9,0,3,12,5,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step418391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418393⟩, True.intro⟩, step418394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303994 : Forces 13 101 13 [1,9,0,3,12,5,0,8,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377346
  decide +kernel

theorem step418395 : Forces 13 101 15 [1,9,0,3,0,5,12,8,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418396 : Forces 13 101 15 [1,9,14,3,0,5,12,8,0,7,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step418397 : Forces 13 101 15 [1,9,0,3,14,5,12,8,0,7,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step418398 : Forces 13 101 15 [1,9,0,3,0,5,12,8,14,7,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step377347 : Forces 13 101 14 [1,9,0,3,0,5,12,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step418395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418396⟩, True.intro⟩, step418397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303995 : Forces 13 101 13 [1,9,0,3,0,5,12,8,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step377347
  decide +kernel

theorem step303996 : Forces 13 101 13 [1,9,0,3,0,5,0,8,12,7,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step211439 : Forces 13 101 12 [1,9,0,3,0,5,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step303992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303993⟩, True.intro⟩, step303994⟩, True.intro⟩, step303995⟩, True.intro⟩, step303996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135072 : Forces 13 101 11 [1,9,0,3,0,5,0,8,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step211439
  decide +kernel

theorem step75206 : Forces 13 101 10 [1,9,0,3,0,5,0,8,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step135072
  decide +kernel

theorem step75207 : Forces 13 101 10 [1,0,9,3,0,5,0,8,0,7,4,2] [] Required := by
  refine priced 10002 [(952,p 0xc96941320e61e394818a3122082),(477,p 0xc92941120e61a314814a3122082),(714,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step75208 : Forces 13 101 10 [1,0,0,3,9,5,0,8,0,7,4,2] [] Required := by
  refine priced 50 [(3,p 0xc98941524e61072883906962882),(1,p 0xc98941320e61072873906962882),(1,p 0x12948739c48a1082),(7,p 0x12948739c38a1082),(1,p 0x739c38a1082)] ?_
  decide +kernel

theorem step135073 : Forces 13 101 11 [1,0,0,3,0,5,9,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step135074 : Forces 13 101 11 [1,10,0,3,0,5,9,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step135075 : Forces 13 101 11 [1,0,10,3,0,5,9,8,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step135076 : Forces 13 101 11 [1,0,0,3,10,5,9,8,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step135077 : Forces 13 101 11 [1,0,0,3,0,5,9,8,10,7,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step75209 : Forces 13 101 10 [1,0,0,3,0,5,9,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step135073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135074⟩, step135075⟩, True.intro⟩, step135076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75210 : Forces 13 101 10 [1,0,0,3,0,5,0,8,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step35316 : Forces 13 101 9 [1,0,0,3,0,5,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step75205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75206⟩, step75207⟩, True.intro⟩, step75208⟩, True.intro⟩, step75209⟩, True.intro⟩, step75210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35317 : Forces 13 101 9 [1,0,0,3,0,5,0,0,8,7,4,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15799 : Forces 13 101 8 [1,0,0,3,0,5,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step35311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35312⟩, step35313⟩, True.intro⟩, step35314⟩, True.intro⟩, step35315⟩, step35316⟩, step35317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15800 : Forces 13 101 8 [1,0,0,3,0,0,5,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
