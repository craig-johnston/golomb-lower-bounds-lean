import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23684 : Forces 13 101 9 [1,2,0,6,0,0,5,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23685 : Forces 13 101 9 [1,2,8,6,0,0,5,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step52932 : Forces 13 101 10 [1,2,0,6,8,0,5,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step52933 : Forces 13 101 10 [1,2,9,6,8,0,5,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52934 : Forces 13 101 10 [1,2,0,6,8,9,5,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step52935 : Forces 13 101 10 [1,2,0,6,8,0,5,9,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step103854 : Forces 13 101 11 [1,2,0,6,8,0,5,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103855 : Forces 13 101 11 [1,2,10,6,8,0,5,0,9,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step103856 : Forces 13 101 11 [1,2,0,6,8,10,5,0,9,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step103857 : Forces 13 101 11 [1,2,0,6,8,0,5,10,9,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step257265 : Forces 13 101 13 [1,2,0,6,8,0,5,0,9,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257266 : Forces 13 101 13 [1,2,12,6,8,0,5,0,9,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step257267 : Forces 13 101 13 [1,2,0,6,8,12,5,0,9,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257268 : Forces 13 101 13 [1,2,0,6,8,0,5,12,9,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169665 : Forces 13 101 12 [1,2,0,6,8,0,5,0,9,10,7,4] [] Required := by
  refine splitGap ?_ step257265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257266⟩, True.intro⟩, True.intro⟩, step257267⟩, True.intro⟩, step257268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103858 : Forces 13 101 11 [1,2,0,6,8,0,5,0,9,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169665
  decide +kernel

theorem step52936 : Forces 13 101 10 [1,2,0,6,8,0,5,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step103854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103855⟩, True.intro⟩, True.intro⟩, step103856⟩, True.intro⟩, step103857⟩, True.intro⟩, step103858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103859 : Forces 13 101 11 [1,2,0,6,8,0,5,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103860 : Forces 13 101 11 [1,2,10,6,8,0,5,0,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step257269 : Forces 13 101 13 [1,2,0,6,8,10,5,0,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step257270 : Forces 13 101 13 [1,2,12,6,8,10,5,0,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step350585 : Forces 13 101 14 [1,2,0,6,8,10,5,12,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350586 : Forces 13 101 14 [1,2,13,6,8,10,5,12,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350587 : Forces 13 101 14 [1,2,0,6,8,10,5,12,13,9,7,4] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step257271 : Forces 13 101 13 [1,2,0,6,8,10,5,12,0,9,7,4] [] Required := by
  refine splitGap ?_ step350585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350588 : Forces 13 101 14 [1,2,0,6,8,10,5,0,12,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350589 : Forces 13 101 14 [1,2,13,6,8,10,5,0,12,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350590 : Forces 13 101 14 [1,2,0,6,8,10,5,13,12,9,7,4] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step257272 : Forces 13 101 13 [1,2,0,6,8,10,5,0,12,9,7,4] [] Required := by
  refine splitGap ?_ step350588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169666 : Forces 13 101 12 [1,2,0,6,8,10,5,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step257269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257271⟩, step257272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103861 : Forces 13 101 11 [1,2,0,6,8,10,5,0,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169666
  decide +kernel

theorem step257273 : Forces 13 101 13 [1,2,0,6,8,0,5,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257274 : Forces 13 101 13 [1,2,12,6,8,0,5,10,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step257275 : Forces 13 101 13 [1,2,0,6,8,12,5,10,0,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257276 : Forces 13 101 13 [1,2,0,6,8,0,5,10,12,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169667 : Forces 13 101 12 [1,2,0,6,8,0,5,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step257273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257274⟩, True.intro⟩, True.intro⟩, step257275⟩, True.intro⟩, True.intro⟩, step257276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103862 : Forces 13 101 11 [1,2,0,6,8,0,5,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169667
  decide +kernel

theorem step257277 : Forces 13 101 13 [1,2,0,6,8,0,5,0,10,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257278 : Forces 13 101 13 [1,2,12,6,8,0,5,0,10,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step257279 : Forces 13 101 13 [1,2,0,6,8,12,5,0,10,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257280 : Forces 13 101 13 [1,2,0,6,8,0,5,12,10,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169668 : Forces 13 101 12 [1,2,0,6,8,0,5,0,10,9,7,4] [] Required := by
  refine splitGap ?_ step257277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257278⟩, True.intro⟩, True.intro⟩, step257279⟩, True.intro⟩, step257280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103863 : Forces 13 101 11 [1,2,0,6,8,0,5,0,10,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169668
  decide +kernel

theorem step52937 : Forces 13 101 10 [1,2,0,6,8,0,5,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step103859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103860⟩, True.intro⟩, True.intro⟩, step103861⟩, True.intro⟩, step103862⟩, step103863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23686 : Forces 13 101 9 [1,2,0,6,8,0,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step52932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52933⟩, True.intro⟩, True.intro⟩, step52934⟩, True.intro⟩, step52935⟩, step52936⟩, step52937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52938 : Forces 13 101 10 [1,2,0,6,0,8,5,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52939 : Forces 13 101 10 [1,2,9,6,0,8,5,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103864 : Forces 13 101 11 [1,2,0,6,9,8,5,0,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step103865 : Forces 13 101 11 [1,2,10,6,9,8,5,0,0,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103866 : Forces 13 101 11 [1,2,0,6,9,8,5,10,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step103867 : Forces 13 101 11 [1,2,0,6,9,8,5,0,10,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step103868 : Forces 13 101 11 [1,2,0,6,9,8,5,0,0,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step52940 : Forces 13 101 10 [1,2,0,6,9,8,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step103864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103866⟩, step103867⟩, step103868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103869 : Forces 13 101 11 [1,2,0,6,0,8,5,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103870 : Forces 13 101 11 [1,2,10,6,0,8,5,9,0,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103871 : Forces 13 101 11 [1,2,0,6,10,8,5,9,0,0,7,4] [] Required := by
  refine priced 9999 [(417,p 0x659312816938a4984a4a3c718838c2),(416,p 0x32c96940a49c4a4c2c518828c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step257281 : Forces 13 101 13 [1,2,0,6,0,8,5,9,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257282 : Forces 13 101 13 [1,2,12,6,0,8,5,9,10,0,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257283 : Forces 13 101 13 [1,2,0,6,12,8,5,9,10,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257284 : Forces 13 101 13 [1,2,0,6,0,8,5,9,10,12,7,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step169669 : Forces 13 101 12 [1,2,0,6,0,8,5,9,10,0,7,4] [] Required := by
  refine splitGap ?_ step257281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257282⟩, True.intro⟩, step257283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103872 : Forces 13 101 11 [1,2,0,6,0,8,5,9,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169669
  decide +kernel

theorem step257285 : Forces 13 101 13 [1,2,0,6,0,8,5,9,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257286 : Forces 13 101 13 [1,2,12,6,0,8,5,9,0,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step432525 : Forces 13 101 16 [1,2,0,6,12,8,5,9,0,10,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432526 : Forces 13 101 16 [1,2,15,6,12,8,5,9,0,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step432527 : Forces 13 101 16 [1,2,0,6,12,8,5,9,15,10,7,4] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step404641 : Forces 13 101 15 [1,2,0,6,12,8,5,9,0,10,7,4] [] Required := by
  refine splitGap ?_ step432525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350591 : Forces 13 101 14 [1,2,0,6,12,8,5,9,0,10,7,4] [] Required := by
  refine advance 6 8 ?_ step404641
  decide +kernel

theorem step257287 : Forces 13 101 13 [1,2,0,6,12,8,5,9,0,10,7,4] [] Required := by
  refine advance 5 7 ?_ step350591
  decide +kernel

theorem step257288 : Forces 13 101 13 [1,2,0,6,0,8,5,9,12,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169670 : Forces 13 101 12 [1,2,0,6,0,8,5,9,0,10,7,4] [] Required := by
  refine splitGap ?_ step257285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257286⟩, True.intro⟩, step257287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103873 : Forces 13 101 11 [1,2,0,6,0,8,5,9,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169670
  decide +kernel

theorem step52941 : Forces 13 101 10 [1,2,0,6,0,8,5,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step103869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103870⟩, True.intro⟩, step103871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103872⟩, step103873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103874 : Forces 13 101 11 [1,2,0,6,0,8,5,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step103875 : Forces 13 101 11 [1,2,10,6,0,8,5,0,9,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103876 : Forces 13 101 11 [1,2,0,6,10,8,5,0,9,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071683094144a083c718838c2),(3,p 0x3262924c941c420c24418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step257289 : Forces 13 101 13 [1,2,0,6,0,8,5,10,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257290 : Forces 13 101 13 [1,2,12,6,0,8,5,10,9,0,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step257291 : Forces 13 101 13 [1,2,0,6,12,8,5,10,9,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257292 : Forces 13 101 13 [1,2,0,6,0,8,5,10,9,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step169671 : Forces 13 101 12 [1,2,0,6,0,8,5,10,9,0,7,4] [] Required := by
  refine splitGap ?_ step257289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257290⟩, True.intro⟩, step257291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103877 : Forces 13 101 11 [1,2,0,6,0,8,5,10,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169671
  decide +kernel

theorem step103878 : Forces 13 101 11 [1,2,0,6,0,8,5,0,9,10,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52942 : Forces 13 101 10 [1,2,0,6,0,8,5,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step103874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103875⟩, True.intro⟩, step103876⟩, True.intro⟩, True.intro⟩, step103877⟩, True.intro⟩, step103878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103879 : Forces 13 101 11 [1,2,0,6,0,8,5,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103880 : Forces 13 101 11 [1,2,10,6,0,8,5,0,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step103881 : Forces 13 101 11 [1,2,0,6,10,8,5,0,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step257293 : Forces 13 101 13 [1,2,0,6,0,8,5,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257294 : Forces 13 101 13 [1,2,12,6,0,8,5,10,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step257295 : Forces 13 101 13 [1,2,0,6,12,8,5,10,0,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257296 : Forces 13 101 13 [1,2,0,6,0,8,5,10,12,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step169672 : Forces 13 101 12 [1,2,0,6,0,8,5,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step257293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257294⟩, True.intro⟩, step257295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103882 : Forces 13 101 11 [1,2,0,6,0,8,5,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169672
  decide +kernel

theorem step103883 : Forces 13 101 11 [1,2,0,6,0,8,5,0,10,9,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52943 : Forces 13 101 10 [1,2,0,6,0,8,5,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step103879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103880⟩, True.intro⟩, step103881⟩, True.intro⟩, True.intro⟩, step103882⟩, step103883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23687 : Forces 13 101 9 [1,2,0,6,0,8,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step52938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52939⟩, True.intro⟩, step52940⟩, True.intro⟩, True.intro⟩, step52941⟩, step52942⟩, step52943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52944 : Forces 13 101 10 [1,2,0,6,0,0,5,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step52945 : Forces 13 101 10 [1,2,9,6,0,0,5,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103884 : Forces 13 101 11 [1,2,0,6,9,0,5,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step103885 : Forces 13 101 11 [1,2,10,6,9,0,5,8,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step103886 : Forces 13 101 11 [1,2,0,6,9,10,5,8,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step103887 : Forces 13 101 11 [1,2,0,6,9,0,5,8,10,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step257297 : Forces 13 101 13 [1,2,0,6,9,0,5,8,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257298 : Forces 13 101 13 [1,2,12,6,9,0,5,8,0,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step257299 : Forces 13 101 13 [1,2,0,6,9,12,5,8,0,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257300 : Forces 13 101 13 [1,2,0,6,9,0,5,8,12,10,7,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step169673 : Forces 13 101 12 [1,2,0,6,9,0,5,8,0,10,7,4] [] Required := by
  refine splitGap ?_ step257297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257298⟩, True.intro⟩, True.intro⟩, step257299⟩, True.intro⟩, True.intro⟩, step257300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103888 : Forces 13 101 11 [1,2,0,6,9,0,5,8,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169673
  decide +kernel

theorem step52946 : Forces 13 101 10 [1,2,0,6,9,0,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step103884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103885⟩, True.intro⟩, True.intro⟩, step103886⟩, True.intro⟩, True.intro⟩, step103887⟩, step103888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103889 : Forces 13 101 11 [1,2,0,6,0,9,5,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103890 : Forces 13 101 11 [1,2,10,6,0,9,5,8,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step103891 : Forces 13 101 11 [1,2,0,6,10,9,5,8,0,0,7,4] [] Required := by
  refine priced 9999 [(417,p 0x659312816938a4984a4a3c718838c2),(416,p 0x32c96940a49c4a4c2c518828c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step257301 : Forces 13 101 13 [1,2,0,6,0,9,5,8,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257302 : Forces 13 101 13 [1,2,12,6,0,9,5,8,10,0,7,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step257303 : Forces 13 101 13 [1,2,0,6,12,9,5,8,10,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step257304 : Forces 13 101 13 [1,2,0,6,0,9,5,8,10,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step169674 : Forces 13 101 12 [1,2,0,6,0,9,5,8,10,0,7,4] [] Required := by
  refine splitGap ?_ step257301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257302⟩, True.intro⟩, step257303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103892 : Forces 13 101 11 [1,2,0,6,0,9,5,8,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169674
  decide +kernel

theorem step257305 : Forces 13 101 13 [1,2,0,6,0,9,5,8,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257306 : Forces 13 101 13 [1,2,12,6,0,9,5,8,0,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step257307 : Forces 13 101 13 [1,2,0,6,12,9,5,8,0,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257308 : Forces 13 101 13 [1,2,0,6,0,9,5,8,12,10,7,4] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step169675 : Forces 13 101 12 [1,2,0,6,0,9,5,8,0,10,7,4] [] Required := by
  refine splitGap ?_ step257305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257306⟩, True.intro⟩, step257307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103893 : Forces 13 101 11 [1,2,0,6,0,9,5,8,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169675
  decide +kernel

theorem step52947 : Forces 13 101 10 [1,2,0,6,0,9,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step103889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103890⟩, True.intro⟩, step103891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103892⟩, step103893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103894 : Forces 13 101 11 [1,2,0,6,0,0,5,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step103895 : Forces 13 101 11 [1,2,10,6,0,0,5,8,9,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step103896 : Forces 13 101 11 [1,2,0,6,10,0,5,8,9,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step257309 : Forces 13 101 13 [1,2,0,6,0,10,5,8,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257310 : Forces 13 101 13 [1,2,12,6,0,10,5,8,9,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step257311 : Forces 13 101 13 [1,2,0,6,12,10,5,8,9,0,7,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step257312 : Forces 13 101 13 [1,2,0,6,0,10,5,8,9,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step169676 : Forces 13 101 12 [1,2,0,6,0,10,5,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step257309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257310⟩, True.intro⟩, step257311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103897 : Forces 13 101 11 [1,2,0,6,0,10,5,8,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169676
  decide +kernel

theorem step103898 : Forces 13 101 11 [1,2,0,6,0,0,5,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52948 : Forces 13 101 10 [1,2,0,6,0,0,5,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step103894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103895⟩, True.intro⟩, step103896⟩, step103897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103899 : Forces 13 101 11 [1,2,0,6,0,0,5,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step103900 : Forces 13 101 11 [1,2,10,6,0,0,5,8,0,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step103901 : Forces 13 101 11 [1,2,0,6,10,0,5,8,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step257313 : Forces 13 101 13 [1,2,0,6,0,10,5,8,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257314 : Forces 13 101 13 [1,2,12,6,0,10,5,8,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step404642 : Forces 13 101 15 [1,2,0,6,12,10,5,8,0,9,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404643 : Forces 13 101 15 [1,2,14,6,12,10,5,8,0,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step404644 : Forces 13 101 15 [1,2,0,6,12,10,5,8,14,9,7,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step350592 : Forces 13 101 14 [1,2,0,6,12,10,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step404642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257315 : Forces 13 101 13 [1,2,0,6,12,10,5,8,0,9,7,4] [] Required := by
  refine advance 6 8 ?_ step350592
  decide +kernel

theorem step257316 : Forces 13 101 13 [1,2,0,6,0,10,5,8,12,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step169677 : Forces 13 101 12 [1,2,0,6,0,10,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step257313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257314⟩, True.intro⟩, step257315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103902 : Forces 13 101 11 [1,2,0,6,0,10,5,8,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169677
  decide +kernel

theorem step103903 : Forces 13 101 11 [1,2,0,6,0,0,5,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step52949 : Forces 13 101 10 [1,2,0,6,0,0,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step103899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103900⟩, True.intro⟩, step103901⟩, step103902⟩, True.intro⟩, True.intro⟩, step103903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23688 : Forces 13 101 9 [1,2,0,6,0,0,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step52944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52945⟩, True.intro⟩, step52946⟩, step52947⟩, True.intro⟩, True.intro⟩, step52948⟩, step52949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52950 : Forces 13 101 10 [1,2,0,6,0,0,5,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step52951 : Forces 13 101 10 [1,2,9,6,0,0,5,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103904 : Forces 13 101 11 [1,2,0,6,9,0,5,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103905 : Forces 13 101 11 [1,2,10,6,9,0,5,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step103906 : Forces 13 101 11 [1,2,0,6,9,10,5,0,8,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step103907 : Forces 13 101 11 [1,2,0,6,9,0,5,10,8,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step257317 : Forces 13 101 13 [1,2,0,6,9,0,5,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257318 : Forces 13 101 13 [1,2,12,6,9,0,5,0,8,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step257319 : Forces 13 101 13 [1,2,0,6,9,12,5,0,8,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257320 : Forces 13 101 13 [1,2,0,6,9,0,5,12,8,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step169678 : Forces 13 101 12 [1,2,0,6,9,0,5,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step257317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257318⟩, True.intro⟩, True.intro⟩, step257319⟩, True.intro⟩, step257320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103908 : Forces 13 101 11 [1,2,0,6,9,0,5,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169678
  decide +kernel

theorem step52952 : Forces 13 101 10 [1,2,0,6,9,0,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step103904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103905⟩, True.intro⟩, True.intro⟩, step103906⟩, True.intro⟩, step103907⟩, True.intro⟩, step103908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103909 : Forces 13 101 11 [1,2,0,6,0,9,5,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step103910 : Forces 13 101 11 [1,2,10,6,0,9,5,0,8,0,7,4] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x193149264a0e21061e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step257321 : Forces 13 101 13 [1,2,0,6,10,9,5,0,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257322 : Forces 13 101 13 [1,2,12,6,10,9,5,0,8,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257323 : Forces 13 101 13 [1,2,0,6,10,9,5,12,8,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step257324 : Forces 13 101 13 [1,2,0,6,10,9,5,0,8,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step169679 : Forces 13 101 12 [1,2,0,6,10,9,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step257321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257323⟩, True.intro⟩, step257324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103911 : Forces 13 101 11 [1,2,0,6,10,9,5,0,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169679
  decide +kernel

theorem step257325 : Forces 13 101 13 [1,2,0,6,0,9,5,10,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257326 : Forces 13 101 13 [1,2,12,6,0,9,5,10,8,0,7,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step257327 : Forces 13 101 13 [1,2,0,6,12,9,5,10,8,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step257328 : Forces 13 101 13 [1,2,0,6,0,9,5,10,8,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step169680 : Forces 13 101 12 [1,2,0,6,0,9,5,10,8,0,7,4] [] Required := by
  refine splitGap ?_ step257325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257326⟩, True.intro⟩, step257327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103912 : Forces 13 101 11 [1,2,0,6,0,9,5,10,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169680
  decide +kernel

theorem step103913 : Forces 13 101 11 [1,2,0,6,0,9,5,0,8,10,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52953 : Forces 13 101 10 [1,2,0,6,0,9,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step103909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103910⟩, True.intro⟩, step103911⟩, True.intro⟩, True.intro⟩, step103912⟩, True.intro⟩, step103913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103914 : Forces 13 101 11 [1,2,0,6,0,0,5,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step103915 : Forces 13 101 11 [1,2,10,6,0,0,5,9,8,0,7,4] [] Required := by
  refine priced 5 [(1,p 0x64b52479a2948),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step103916 : Forces 13 101 11 [1,2,0,6,10,0,5,9,8,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step257329 : Forces 13 101 13 [1,2,0,6,0,10,5,9,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257330 : Forces 13 101 13 [1,2,12,6,0,10,5,9,8,0,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257331 : Forces 13 101 13 [1,2,0,6,12,10,5,9,8,0,7,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step257332 : Forces 13 101 13 [1,2,0,6,0,10,5,9,8,12,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169681 : Forces 13 101 12 [1,2,0,6,0,10,5,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step257329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257330⟩, True.intro⟩, step257331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103917 : Forces 13 101 11 [1,2,0,6,0,10,5,9,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169681
  decide +kernel

theorem step103918 : Forces 13 101 11 [1,2,0,6,0,0,5,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52954 : Forces 13 101 10 [1,2,0,6,0,0,5,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step103914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103915⟩, True.intro⟩, step103916⟩, step103917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103919 : Forces 13 101 11 [1,2,0,6,0,0,5,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step103920 : Forces 13 101 11 [1,2,10,6,0,0,5,0,8,9,7,4] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step103921 : Forces 13 101 11 [1,2,0,6,10,0,5,0,8,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step103922 : Forces 13 101 11 [1,2,0,6,0,10,5,0,8,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103923 : Forces 13 101 11 [1,2,0,6,0,0,5,10,8,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step52955 : Forces 13 101 10 [1,2,0,6,0,0,5,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step103919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103920⟩, True.intro⟩, step103921⟩, step103922⟩, True.intro⟩, step103923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23689 : Forces 13 101 9 [1,2,0,6,0,0,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step52950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52951⟩, True.intro⟩, step52952⟩, step52953⟩, True.intro⟩, step52954⟩, True.intro⟩, step52955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52956 : Forces 13 101 10 [1,2,0,6,0,0,5,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step52957 : Forces 13 101 10 [1,2,9,6,0,0,5,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52958 : Forces 13 101 10 [1,2,0,6,9,0,5,0,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103924 : Forces 13 101 11 [1,2,0,6,0,9,5,0,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103925 : Forces 13 101 11 [1,2,10,6,0,9,5,0,0,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step103926 : Forces 13 101 11 [1,2,0,6,10,9,5,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step103927 : Forces 13 101 11 [1,2,0,6,0,9,5,10,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step103928 : Forces 13 101 11 [1,2,0,6,0,9,5,0,10,8,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52959 : Forces 13 101 10 [1,2,0,6,0,9,5,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step103924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103925⟩, True.intro⟩, step103926⟩, True.intro⟩, True.intro⟩, step103927⟩, step103928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103929 : Forces 13 101 11 [1,2,0,6,0,0,5,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step103930 : Forces 13 101 11 [1,2,10,6,0,0,5,9,0,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step257333 : Forces 13 101 13 [1,2,0,6,10,0,5,9,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257334 : Forces 13 101 13 [1,2,12,6,10,0,5,9,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step350593 : Forces 13 101 14 [1,2,0,6,10,12,5,9,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350594 : Forces 13 101 14 [1,2,13,6,10,12,5,9,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step350595 : Forces 13 101 14 [1,2,0,6,10,12,5,9,13,8,7,4] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step257335 : Forces 13 101 13 [1,2,0,6,10,12,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step350593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257336 : Forces 13 101 13 [1,2,0,6,10,0,5,9,12,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step169682 : Forces 13 101 12 [1,2,0,6,10,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step257333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257334⟩, True.intro⟩, True.intro⟩, step257335⟩, True.intro⟩, True.intro⟩, step257336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103931 : Forces 13 101 11 [1,2,0,6,10,0,5,9,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step169682
  decide +kernel

theorem step103932 : Forces 13 101 11 [1,2,0,6,0,10,5,9,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103933 : Forces 13 101 11 [1,2,0,6,0,0,5,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52960 : Forces 13 101 10 [1,2,0,6,0,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step103929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103930⟩, True.intro⟩, step103931⟩, step103932⟩, True.intro⟩, True.intro⟩, step103933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103934 : Forces 13 101 11 [1,2,0,6,0,0,5,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step103935 : Forces 13 101 11 [1,2,10,6,0,0,5,0,9,8,7,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step257337 : Forces 13 101 13 [1,2,0,6,10,0,5,0,9,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257338 : Forces 13 101 13 [1,2,12,6,10,0,5,0,9,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step257339 : Forces 13 101 13 [1,2,0,6,10,12,5,0,9,8,7,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step257340 : Forces 13 101 13 [1,2,0,6,10,0,5,12,9,8,7,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step169683 : Forces 13 101 12 [1,2,0,6,10,0,5,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step257337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257338⟩, True.intro⟩, True.intro⟩, step257339⟩, True.intro⟩, step257340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103936 : Forces 13 101 11 [1,2,0,6,10,0,5,0,9,8,7,4] [] Required := by
  refine advance 10 12 ?_ step169683
  decide +kernel

theorem step103937 : Forces 13 101 11 [1,2,0,6,0,10,5,0,9,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103938 : Forces 13 101 11 [1,2,0,6,0,0,5,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step52961 : Forces 13 101 10 [1,2,0,6,0,0,5,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step103934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103935⟩, True.intro⟩, step103936⟩, step103937⟩, True.intro⟩, step103938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23690 : Forces 13 101 9 [1,2,0,6,0,0,5,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step52956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52957⟩, True.intro⟩, step52958⟩, step52959⟩, True.intro⟩, step52960⟩, step52961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10836 : Forces 13 101 8 [1,2,0,6,0,0,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step23684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23685⟩, True.intro⟩, step23686⟩, step23687⟩, True.intro⟩, step23688⟩, step23689⟩, step23690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10837 : Forces 13 101 8 [1,2,0,0,6,0,5,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10838 : Forces 13 101 8 [1,2,7,0,6,0,5,0,0,0,0,4] [] Required := by
  refine priced 10000 [(99,p 0xcb2caa520e4c831478e41872083902),(33,p 0xcb2caa520e44831478c41852082902),(795,p 0xcb2caa520e44831468a41852082902),(33,p 0xcb2ca64a0e44831468a41852082902),(33,p 0xcb2aa64a0e3c731468a41852082902),(100,p 0x32caa990838f1cc5162106),(1854,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step10839 : Forces 13 101 8 [1,2,0,7,6,0,5,0,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step23691 : Forces 13 101 9 [1,2,0,0,6,7,5,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step23692 : Forces 13 101 9 [1,2,8,0,6,7,5,0,0,0,0,4] [] Required := by
  refine priced 9997 [(263,p 0x6596592d0714830a41488e41872083902),(263,p 0x659659290714830941478e41872083902),(1053,p 0x195d544841c2108),(263,p 0x6555484202108)] ?_
  decide +kernel

theorem step23693 : Forces 13 101 9 [1,2,0,8,6,7,5,0,0,0,0,4] [] Required := by
  refine priced 15 [(1,p 0x6596592d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step23694 : Forces 13 101 9 [1,2,0,0,6,7,5,8,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23695 : Forces 13 101 9 [1,2,0,0,6,7,5,0,8,0,0,4] [] Required := by
  refine priced 10000 [(238,p 0x659314932620e29061482913c718838c2),(238,p 0x6593149325a0e29061282913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x1964a524890838b1c318818c2)] ?_
  decide +kernel

theorem step23696 : Forces 13 101 9 [1,2,0,0,6,7,5,0,0,8,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step23697 : Forces 13 101 9 [1,2,0,0,6,7,5,0,0,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10840 : Forces 13 101 8 [1,2,0,0,6,7,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23692⟩, step23693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23694⟩, step23695⟩, step23696⟩, step23697⟩, True.intro⟩
  decide +kernel

theorem step23698 : Forces 13 101 9 [1,2,0,0,6,0,5,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step23699 : Forces 13 101 9 [1,2,8,0,6,0,5,7,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x6595ca4a04a4e44831468a41852082902),(1,p 0x195494a4318c),(1,p 0x175494a4318c),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step23700 : Forces 13 101 9 [1,2,0,8,6,0,5,7,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step23701 : Forces 13 101 9 [1,2,0,0,6,8,5,7,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23702 : Forces 13 101 9 [1,2,0,0,6,0,5,7,8,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step52962 : Forces 13 101 10 [1,2,0,0,6,0,5,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step52963 : Forces 13 101 10 [1,2,9,0,6,0,5,7,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step52964 : Forces 13 101 10 [1,2,0,9,6,0,5,7,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step52965 : Forces 13 101 10 [1,2,0,0,6,9,5,7,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52966 : Forces 13 101 10 [1,2,0,0,6,0,5,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step103939 : Forces 13 101 11 [1,2,0,0,6,0,5,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103940 : Forces 13 101 11 [1,2,10,0,6,0,5,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103941 : Forces 13 101 11 [1,2,0,10,6,0,5,7,0,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step103942 : Forces 13 101 11 [1,2,0,0,6,10,5,7,0,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103943 : Forces 13 101 11 [1,2,0,0,6,0,5,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52967 : Forces 13 101 10 [1,2,0,0,6,0,5,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step103939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103940⟩, step103941⟩, True.intro⟩, step103942⟩, True.intro⟩, True.intro⟩, step103943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23703 : Forces 13 101 9 [1,2,0,0,6,0,5,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step52962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52963⟩, step52964⟩, True.intro⟩, step52965⟩, True.intro⟩, True.intro⟩, step52966⟩, True.intro⟩, step52967⟩, True.intro⟩
  decide +kernel

theorem step23704 : Forces 13 101 9 [1,2,0,0,6,0,5,7,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10841 : Forces 13 101 8 [1,2,0,0,6,0,5,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23699⟩, step23700⟩, True.intro⟩, step23701⟩, True.intro⟩, True.intro⟩, step23702⟩, step23703⟩, step23704⟩, True.intro⟩
  decide +kernel

end Pure13L101
