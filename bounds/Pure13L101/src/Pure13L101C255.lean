import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56374 : Forces 13 101 10 [1,5,0,2,0,0,0,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step56375 : Forces 13 101 10 [1,5,9,2,0,0,0,0,8,0,4,3] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step56376 : Forces 13 101 10 [1,5,0,2,9,0,0,0,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x3262925d344731439882c518828c2),(1,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step108379 : Forces 13 101 11 [1,5,0,2,0,9,0,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108380 : Forces 13 101 11 [1,5,10,2,0,9,0,0,8,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step174916 : Forces 13 101 12 [1,5,0,2,10,9,0,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step174917 : Forces 13 101 12 [1,5,11,2,10,9,0,0,8,0,4,3] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step353431 : Forces 13 101 14 [1,5,0,2,10,9,11,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353432 : Forces 13 101 14 [1,5,13,2,10,9,11,0,8,0,4,3] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step353433 : Forces 13 101 14 [1,5,0,2,10,9,11,13,8,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step353434 : Forces 13 101 14 [1,5,0,2,10,9,11,0,8,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263028 : Forces 13 101 13 [1,5,0,2,10,9,11,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step353431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353433⟩, True.intro⟩, step353434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174918 : Forces 13 101 12 [1,5,0,2,10,9,11,0,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step263028
  decide +kernel

theorem step174919 : Forces 13 101 12 [1,5,0,2,10,9,0,11,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step174920 : Forces 13 101 12 [1,5,0,2,10,9,0,0,8,11,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step108381 : Forces 13 101 11 [1,5,0,2,10,9,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step174916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174918⟩, step174919⟩, True.intro⟩, step174920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174921 : Forces 13 101 12 [1,5,0,2,0,9,10,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174922 : Forces 13 101 12 [1,5,11,2,0,9,10,0,8,0,4,3] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step263029 : Forces 13 101 13 [1,5,0,2,11,9,10,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step263030 : Forces 13 101 13 [1,5,12,2,11,9,10,0,8,0,4,3] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step263031 : Forces 13 101 13 [1,5,0,2,11,9,10,12,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step263032 : Forces 13 101 13 [1,5,0,2,11,9,10,0,8,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174923 : Forces 13 101 12 [1,5,0,2,11,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step263029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263031⟩, True.intro⟩, step263032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174924 : Forces 13 101 12 [1,5,0,2,0,9,10,11,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step174925 : Forces 13 101 12 [1,5,0,2,0,9,10,0,8,11,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step108382 : Forces 13 101 11 [1,5,0,2,0,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step174921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174922⟩, True.intro⟩, step174923⟩, True.intro⟩, True.intro⟩, step174924⟩, True.intro⟩, step174925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174926 : Forces 13 101 12 [1,5,0,2,0,9,0,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174927 : Forces 13 101 12 [1,5,11,2,0,9,0,10,8,0,4,3] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step263033 : Forces 13 101 13 [1,5,0,2,11,9,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step263034 : Forces 13 101 13 [1,5,12,2,11,9,0,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step263035 : Forces 13 101 13 [1,5,0,2,11,9,12,10,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step263036 : Forces 13 101 13 [1,5,0,2,11,9,0,10,8,12,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step174928 : Forces 13 101 12 [1,5,0,2,11,9,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step263033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263035⟩, True.intro⟩, True.intro⟩, step263036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263037 : Forces 13 101 13 [1,5,0,2,0,9,11,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263038 : Forces 13 101 13 [1,5,12,2,0,9,11,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step263039 : Forces 13 101 13 [1,5,0,2,12,9,11,10,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step263040 : Forces 13 101 13 [1,5,0,2,0,9,11,10,8,12,4,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174929 : Forces 13 101 12 [1,5,0,2,0,9,11,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step263037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263038⟩, True.intro⟩, step263039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174930 : Forces 13 101 12 [1,5,0,2,0,9,0,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108383 : Forces 13 101 11 [1,5,0,2,0,9,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step174926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174927⟩, True.intro⟩, step174928⟩, True.intro⟩, step174929⟩, True.intro⟩, True.intro⟩, step174930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174931 : Forces 13 101 12 [1,5,0,2,0,9,0,0,8,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174932 : Forces 13 101 12 [1,5,11,2,0,9,0,0,8,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step174933 : Forces 13 101 12 [1,5,0,2,11,9,0,0,8,10,4,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step263041 : Forces 13 101 13 [1,5,0,2,0,9,11,0,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step263042 : Forces 13 101 13 [1,5,12,2,0,9,11,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step263043 : Forces 13 101 13 [1,5,0,2,12,9,11,0,8,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step263044 : Forces 13 101 13 [1,5,0,2,0,9,11,12,8,10,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174934 : Forces 13 101 12 [1,5,0,2,0,9,11,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step263041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263042⟩, True.intro⟩, step263043⟩, True.intro⟩, True.intro⟩, step263044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174935 : Forces 13 101 12 [1,5,0,2,0,9,0,11,8,10,4,3] [] Required := by
  refine priced 7 [(1,p 0x1320e61e39482c418820c2)] ?_
  decide +kernel

theorem step108384 : Forces 13 101 11 [1,5,0,2,0,9,0,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step174931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174932⟩, True.intro⟩, step174933⟩, True.intro⟩, step174934⟩, step174935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56377 : Forces 13 101 10 [1,5,0,2,0,9,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step108379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108380⟩, True.intro⟩, step108381⟩, True.intro⟩, step108382⟩, step108383⟩, True.intro⟩, step108384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108385 : Forces 13 101 11 [1,5,0,2,0,0,9,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step108386 : Forces 13 101 11 [1,5,10,2,0,0,9,0,8,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step174936 : Forces 13 101 12 [1,5,0,2,10,0,9,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step174937 : Forces 13 101 12 [1,5,11,2,10,0,9,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step353435 : Forces 13 101 14 [1,5,0,2,10,11,9,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353436 : Forces 13 101 14 [1,5,13,2,10,11,9,0,8,0,4,3] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step353437 : Forces 13 101 14 [1,5,0,2,10,11,9,13,8,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step353438 : Forces 13 101 14 [1,5,0,2,10,11,9,0,8,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263045 : Forces 13 101 13 [1,5,0,2,10,11,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step353435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353437⟩, True.intro⟩, step353438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174938 : Forces 13 101 12 [1,5,0,2,10,11,9,0,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step263045
  decide +kernel

theorem step353439 : Forces 13 101 14 [1,5,0,2,10,0,9,11,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353440 : Forces 13 101 14 [1,5,13,2,10,0,9,11,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step406079 : Forces 13 101 15 [1,5,0,2,10,13,9,11,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406080 : Forces 13 101 15 [1,5,14,2,10,13,9,11,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step406081 : Forces 13 101 15 [1,5,0,2,10,13,9,11,8,14,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step353441 : Forces 13 101 14 [1,5,0,2,10,13,9,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step406079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353442 : Forces 13 101 14 [1,5,0,2,10,0,9,11,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263046 : Forces 13 101 13 [1,5,0,2,10,0,9,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step353439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353440⟩, True.intro⟩, True.intro⟩, step353441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174939 : Forces 13 101 12 [1,5,0,2,10,0,9,11,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step263046
  decide +kernel

theorem step174940 : Forces 13 101 12 [1,5,0,2,10,0,9,0,8,11,4,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step108387 : Forces 13 101 11 [1,5,0,2,10,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step174936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174937⟩, True.intro⟩, True.intro⟩, step174938⟩, True.intro⟩, step174939⟩, True.intro⟩, step174940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174941 : Forces 13 101 12 [1,5,0,2,0,10,9,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174942 : Forces 13 101 12 [1,5,11,2,0,10,9,0,8,0,4,3] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step263047 : Forces 13 101 13 [1,5,0,2,11,10,9,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step263048 : Forces 13 101 13 [1,5,12,2,11,10,9,0,8,0,4,3] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step263049 : Forces 13 101 13 [1,5,0,2,11,10,9,12,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step263050 : Forces 13 101 13 [1,5,0,2,11,10,9,0,8,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step174943 : Forces 13 101 12 [1,5,0,2,11,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step263047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263049⟩, True.intro⟩, step263050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174944 : Forces 13 101 12 [1,5,0,2,0,10,9,11,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step174945 : Forces 13 101 12 [1,5,0,2,0,10,9,0,8,11,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step108388 : Forces 13 101 11 [1,5,0,2,0,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step174941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174942⟩, True.intro⟩, step174943⟩, True.intro⟩, True.intro⟩, step174944⟩, True.intro⟩, step174945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174946 : Forces 13 101 12 [1,5,0,2,0,0,9,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174947 : Forces 13 101 12 [1,5,11,2,0,0,9,10,8,0,4,3] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step263051 : Forces 13 101 13 [1,5,0,2,11,0,9,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step263052 : Forces 13 101 13 [1,5,12,2,11,0,9,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step406082 : Forces 13 101 15 [1,5,0,2,11,12,9,10,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406083 : Forces 13 101 15 [1,5,14,2,11,12,9,10,8,0,4,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step406084 : Forces 13 101 15 [1,5,0,2,11,12,9,10,8,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353443 : Forces 13 101 14 [1,5,0,2,11,12,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step406082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263053 : Forces 13 101 13 [1,5,0,2,11,12,9,10,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353443
  decide +kernel

theorem step263054 : Forces 13 101 13 [1,5,0,2,11,0,9,10,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174948 : Forces 13 101 12 [1,5,0,2,11,0,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step263051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263052⟩, True.intro⟩, True.intro⟩, step263053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263055 : Forces 13 101 13 [1,5,0,2,0,11,9,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263056 : Forces 13 101 13 [1,5,12,2,0,11,9,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step353444 : Forces 13 101 14 [1,5,0,2,12,11,9,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353445 : Forces 13 101 14 [1,5,13,2,12,11,9,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step353446 : Forces 13 101 14 [1,5,0,2,12,11,9,10,8,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263057 : Forces 13 101 13 [1,5,0,2,12,11,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step353444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263058 : Forces 13 101 13 [1,5,0,2,0,11,9,10,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174949 : Forces 13 101 12 [1,5,0,2,0,11,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step263055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263056⟩, True.intro⟩, step263057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174950 : Forces 13 101 12 [1,5,0,2,0,0,9,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108389 : Forces 13 101 11 [1,5,0,2,0,0,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step174946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174947⟩, True.intro⟩, step174948⟩, step174949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174951 : Forces 13 101 12 [1,5,0,2,0,0,9,0,8,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174952 : Forces 13 101 12 [1,5,11,2,0,0,9,0,8,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step263059 : Forces 13 101 13 [1,5,0,2,11,0,9,0,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263060 : Forces 13 101 13 [1,5,12,2,11,0,9,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step263061 : Forces 13 101 13 [1,5,0,2,11,12,9,0,8,10,4,3] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step263062 : Forces 13 101 13 [1,5,0,2,11,0,9,12,8,10,4,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step174953 : Forces 13 101 12 [1,5,0,2,11,0,9,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step263059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263060⟩, True.intro⟩, True.intro⟩, step263061⟩, True.intro⟩, step263062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263063 : Forces 13 101 13 [1,5,0,2,0,11,9,0,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step263064 : Forces 13 101 13 [1,5,12,2,0,11,9,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step263065 : Forces 13 101 13 [1,5,0,2,12,11,9,0,8,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step263066 : Forces 13 101 13 [1,5,0,2,0,11,9,12,8,10,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174954 : Forces 13 101 12 [1,5,0,2,0,11,9,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step263063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263064⟩, True.intro⟩, step263065⟩, True.intro⟩, True.intro⟩, step263066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174955 : Forces 13 101 12 [1,5,0,2,0,0,9,11,8,10,4,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step108390 : Forces 13 101 11 [1,5,0,2,0,0,9,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step174951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174952⟩, True.intro⟩, step174953⟩, step174954⟩, True.intro⟩, step174955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56378 : Forces 13 101 10 [1,5,0,2,0,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step108385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108386⟩, True.intro⟩, step108387⟩, step108388⟩, True.intro⟩, step108389⟩, True.intro⟩, step108390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108391 : Forces 13 101 11 [1,5,0,2,0,0,0,9,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step108392 : Forces 13 101 11 [1,5,10,2,0,0,0,9,8,0,4,3] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step174956 : Forces 13 101 12 [1,5,0,2,10,0,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step174957 : Forces 13 101 12 [1,5,11,2,10,0,0,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step353447 : Forces 13 101 14 [1,5,0,2,10,11,0,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step353448 : Forces 13 101 14 [1,5,13,2,10,11,0,9,8,0,4,3] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step406085 : Forces 13 101 15 [1,5,0,2,10,11,13,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406086 : Forces 13 101 15 [1,5,14,2,10,11,13,9,8,0,4,3] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step406087 : Forces 13 101 15 [1,5,0,2,10,11,13,9,8,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step353449 : Forces 13 101 14 [1,5,0,2,10,11,13,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step406085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353450 : Forces 13 101 14 [1,5,0,2,10,11,0,9,8,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263067 : Forces 13 101 13 [1,5,0,2,10,11,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step353447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353449⟩, True.intro⟩, True.intro⟩, step353450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174958 : Forces 13 101 12 [1,5,0,2,10,11,0,9,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step263067
  decide +kernel

theorem step353451 : Forces 13 101 14 [1,5,0,2,10,0,11,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step353452 : Forces 13 101 14 [1,5,13,2,10,0,11,9,8,0,4,3] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step406088 : Forces 13 101 15 [1,5,0,2,10,13,11,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406089 : Forces 13 101 15 [1,5,14,2,10,13,11,9,8,0,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step433060 : Forces 13 101 16 [1,5,0,2,10,13,11,9,8,14,4,3] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step433061 : Forces 13 101 16 [1,5,15,2,10,13,11,9,8,14,4,3] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step406090 : Forces 13 101 15 [1,5,0,2,10,13,11,9,8,14,4,3] [] Required := by
  refine splitGap ?_ step433060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353453 : Forces 13 101 14 [1,5,0,2,10,13,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step406088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353454 : Forces 13 101 14 [1,5,0,2,10,0,11,9,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263068 : Forces 13 101 13 [1,5,0,2,10,0,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step353451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353452⟩, True.intro⟩, True.intro⟩, step353453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174959 : Forces 13 101 12 [1,5,0,2,10,0,11,9,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step263068
  decide +kernel

theorem step174960 : Forces 13 101 12 [1,5,0,2,10,0,0,9,8,11,4,3] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step108393 : Forces 13 101 11 [1,5,0,2,10,0,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step174956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174957⟩, True.intro⟩, True.intro⟩, step174958⟩, step174959⟩, True.intro⟩, True.intro⟩, step174960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174961 : Forces 13 101 12 [1,5,0,2,0,10,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174962 : Forces 13 101 12 [1,5,11,2,0,10,0,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step263069 : Forces 13 101 13 [1,5,0,2,11,10,0,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step263070 : Forces 13 101 13 [1,5,12,2,11,10,0,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step263071 : Forces 13 101 13 [1,5,0,2,11,10,12,9,8,0,4,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step406091 : Forces 13 101 15 [1,5,0,2,11,10,0,9,8,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406092 : Forces 13 101 15 [1,5,14,2,11,10,0,9,8,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406093 : Forces 13 101 15 [1,5,0,2,11,10,14,9,8,12,4,3] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step353455 : Forces 13 101 14 [1,5,0,2,11,10,0,9,8,12,4,3] [] Required := by
  refine splitGap ?_ step406091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263072 : Forces 13 101 13 [1,5,0,2,11,10,0,9,8,12,4,3] [] Required := by
  refine advance 3 5 ?_ step353455
  decide +kernel

theorem step174963 : Forces 13 101 12 [1,5,0,2,11,10,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step263069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263071⟩, True.intro⟩, True.intro⟩, step263072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263073 : Forces 13 101 13 [1,5,0,2,0,10,11,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263074 : Forces 13 101 13 [1,5,12,2,0,10,11,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step353456 : Forces 13 101 14 [1,5,0,2,12,10,11,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353457 : Forces 13 101 14 [1,5,13,2,12,10,11,9,8,0,4,3] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step353458 : Forces 13 101 14 [1,5,0,2,12,10,11,9,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263075 : Forces 13 101 13 [1,5,0,2,12,10,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step353456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263076 : Forces 13 101 13 [1,5,0,2,0,10,11,9,8,12,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step174964 : Forces 13 101 12 [1,5,0,2,0,10,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step263073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263074⟩, True.intro⟩, step263075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174965 : Forces 13 101 12 [1,5,0,2,0,10,0,9,8,11,4,3] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step108394 : Forces 13 101 11 [1,5,0,2,0,10,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step174961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174962⟩, True.intro⟩, step174963⟩, True.intro⟩, step174964⟩, True.intro⟩, True.intro⟩, step174965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174966 : Forces 13 101 12 [1,5,0,2,0,0,10,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174967 : Forces 13 101 12 [1,5,11,2,0,0,10,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step263077 : Forces 13 101 13 [1,5,0,2,11,0,10,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step263078 : Forces 13 101 13 [1,5,12,2,11,0,10,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step406094 : Forces 13 101 15 [1,5,0,2,11,12,10,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406095 : Forces 13 101 15 [1,5,14,2,11,12,10,9,8,0,4,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step406096 : Forces 13 101 15 [1,5,0,2,11,12,10,9,8,14,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step353459 : Forces 13 101 14 [1,5,0,2,11,12,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step406094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263079 : Forces 13 101 13 [1,5,0,2,11,12,10,9,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step353459
  decide +kernel

theorem step263080 : Forces 13 101 13 [1,5,0,2,11,0,10,9,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174968 : Forces 13 101 12 [1,5,0,2,11,0,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step263077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263078⟩, True.intro⟩, True.intro⟩, step263079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263081 : Forces 13 101 13 [1,5,0,2,0,11,10,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263082 : Forces 13 101 13 [1,5,12,2,0,11,10,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step353460 : Forces 13 101 14 [1,5,0,2,12,11,10,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353461 : Forces 13 101 14 [1,5,13,2,12,11,10,9,8,0,4,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step353462 : Forces 13 101 14 [1,5,0,2,12,11,10,9,8,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step263083 : Forces 13 101 13 [1,5,0,2,12,11,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step353460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263084 : Forces 13 101 13 [1,5,0,2,0,11,10,9,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174969 : Forces 13 101 12 [1,5,0,2,0,11,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step263081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263082⟩, True.intro⟩, step263083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174970 : Forces 13 101 12 [1,5,0,2,0,0,10,9,8,11,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108395 : Forces 13 101 11 [1,5,0,2,0,0,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step174966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174967⟩, True.intro⟩, step174968⟩, step174969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108396 : Forces 13 101 11 [1,5,0,2,0,0,0,9,8,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56379 : Forces 13 101 10 [1,5,0,2,0,0,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step108391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108392⟩, True.intro⟩, step108393⟩, step108394⟩, step108395⟩, True.intro⟩, True.intro⟩, step108396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56380 : Forces 13 101 10 [1,5,0,2,0,0,0,0,8,9,4,3] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step25487 : Forces 13 101 9 [1,5,0,2,0,0,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step56374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56375⟩, True.intro⟩, step56376⟩, step56377⟩, step56378⟩, step56379⟩, True.intro⟩, step56380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56381 : Forces 13 101 10 [1,5,0,2,0,0,0,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step56382 : Forces 13 101 10 [1,5,9,2,0,0,0,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step56383 : Forces 13 101 10 [1,5,0,2,9,0,0,0,0,8,4,3] [] Required := by
  refine priced 10000 [(741,p 0x1965344731439882c518828c2),(370,p 0x1955144731439882c518828c2),(1111,p 0x2689e318c),(1111,p 0x89e318c)] ?_
  decide +kernel

theorem step108397 : Forces 13 101 11 [1,5,0,2,0,9,0,0,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108398 : Forces 13 101 11 [1,5,10,2,0,9,0,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108399 : Forces 13 101 11 [1,5,0,2,10,9,0,0,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step174971 : Forces 13 101 12 [1,5,0,2,0,9,10,0,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174972 : Forces 13 101 12 [1,5,11,2,0,9,10,0,0,8,4,3] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step174973 : Forces 13 101 12 [1,5,0,2,11,9,10,0,0,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210),(1,p 0x4210)] ?_
  decide +kernel

theorem step353463 : Forces 13 101 14 [1,5,0,2,0,9,10,11,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353464 : Forces 13 101 14 [1,5,13,2,0,9,10,11,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353465 : Forces 13 101 14 [1,5,0,2,13,9,10,11,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353466 : Forces 13 101 14 [1,5,0,2,0,9,10,11,13,8,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step263085 : Forces 13 101 13 [1,5,0,2,0,9,10,11,0,8,4,3] [] Required := by
  refine splitGap ?_ step353463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353464⟩, True.intro⟩, step353465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174974 : Forces 13 101 12 [1,5,0,2,0,9,10,11,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263085
  decide +kernel

theorem step174975 : Forces 13 101 12 [1,5,0,2,0,9,10,0,11,8,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step108400 : Forces 13 101 11 [1,5,0,2,0,9,10,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step174971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174972⟩, True.intro⟩, step174973⟩, True.intro⟩, True.intro⟩, step174974⟩, step174975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174976 : Forces 13 101 12 [1,5,0,2,0,9,0,10,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174977 : Forces 13 101 12 [1,5,11,2,0,9,0,10,0,8,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x192d282241cc3462902946),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step174978 : Forces 13 101 12 [1,5,0,2,11,9,0,10,0,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x64b4a0990730739439c834518828c2),(2,p 0x94a439ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step353467 : Forces 13 101 14 [1,5,0,2,0,9,11,10,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353468 : Forces 13 101 14 [1,5,13,2,0,9,11,10,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353469 : Forces 13 101 14 [1,5,0,2,13,9,11,10,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353470 : Forces 13 101 14 [1,5,0,2,0,9,11,10,13,8,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step263086 : Forces 13 101 13 [1,5,0,2,0,9,11,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step353467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353468⟩, True.intro⟩, step353469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174979 : Forces 13 101 12 [1,5,0,2,0,9,11,10,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263086
  decide +kernel

theorem step174980 : Forces 13 101 12 [1,5,0,2,0,9,0,10,11,8,4,3] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step108401 : Forces 13 101 11 [1,5,0,2,0,9,0,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step174976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174977⟩, True.intro⟩, step174978⟩, True.intro⟩, step174979⟩, True.intro⟩, step174980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108402 : Forces 13 101 11 [1,5,0,2,0,9,0,0,10,8,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x4d11ce61a314824418820c2),(1666,p 0x111ce7162948),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step56384 : Forces 13 101 10 [1,5,0,2,0,9,0,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step108397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108398⟩, True.intro⟩, step108399⟩, True.intro⟩, step108400⟩, step108401⟩, step108402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108403 : Forces 13 101 11 [1,5,0,2,0,0,9,0,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step108404 : Forces 13 101 11 [1,5,10,2,0,0,9,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108405 : Forces 13 101 11 [1,5,0,2,10,0,9,0,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step174981 : Forces 13 101 12 [1,5,0,2,0,10,9,0,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174982 : Forces 13 101 12 [1,5,11,2,0,10,9,0,0,8,4,3] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step174983 : Forces 13 101 12 [1,5,0,2,11,10,9,0,0,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210),(1,p 0x4210)] ?_
  decide +kernel

theorem step353471 : Forces 13 101 14 [1,5,0,2,0,10,9,11,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353472 : Forces 13 101 14 [1,5,13,2,0,10,9,11,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353473 : Forces 13 101 14 [1,5,0,2,13,10,9,11,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step406097 : Forces 13 101 15 [1,5,0,2,0,10,9,11,13,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406098 : Forces 13 101 15 [1,5,14,2,0,10,9,11,13,8,4,3] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step406099 : Forces 13 101 15 [1,5,0,2,14,10,9,11,13,8,4,3] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step353474 : Forces 13 101 14 [1,5,0,2,0,10,9,11,13,8,4,3] [] Required := by
  refine splitGap ?_ step406097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406098⟩, True.intro⟩, step406099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263087 : Forces 13 101 13 [1,5,0,2,0,10,9,11,0,8,4,3] [] Required := by
  refine splitGap ?_ step353471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353472⟩, True.intro⟩, step353473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174984 : Forces 13 101 12 [1,5,0,2,0,10,9,11,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263087
  decide +kernel

theorem step174985 : Forces 13 101 12 [1,5,0,2,0,10,9,0,11,8,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step108406 : Forces 13 101 11 [1,5,0,2,0,10,9,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step174981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174982⟩, True.intro⟩, step174983⟩, True.intro⟩, True.intro⟩, step174984⟩, step174985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174986 : Forces 13 101 12 [1,5,0,2,0,0,9,10,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174987 : Forces 13 101 12 [1,5,11,2,0,0,9,10,0,8,4,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step406100 : Forces 13 101 15 [1,5,0,2,11,0,9,10,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406101 : Forces 13 101 15 [1,5,14,2,11,0,9,10,0,8,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step444794 : Forces 13 101 17 [1,5,0,2,11,14,9,10,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444795 : Forces 13 101 17 [1,5,16,2,11,14,9,10,0,8,4,3] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step444796 : Forces 13 101 17 [1,5,0,2,11,14,9,10,16,8,4,3] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step433062 : Forces 13 101 16 [1,5,0,2,11,14,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step444794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406102 : Forces 13 101 15 [1,5,0,2,11,14,9,10,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433062
  decide +kernel

theorem step406103 : Forces 13 101 15 [1,5,0,2,11,0,9,10,14,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step353475 : Forces 13 101 14 [1,5,0,2,11,0,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step406100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406101⟩, True.intro⟩, True.intro⟩, step406102⟩, True.intro⟩, True.intro⟩, step406103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263088 : Forces 13 101 13 [1,5,0,2,11,0,9,10,0,8,4,3] [] Required := by
  refine advance 3 5 ?_ step353475
  decide +kernel

theorem step174988 : Forces 13 101 12 [1,5,0,2,11,0,9,10,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263088
  decide +kernel

theorem step353476 : Forces 13 101 14 [1,5,0,2,0,11,9,10,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353477 : Forces 13 101 14 [1,5,13,2,0,11,9,10,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353478 : Forces 13 101 14 [1,5,0,2,13,11,9,10,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step406104 : Forces 13 101 15 [1,5,0,2,0,11,9,10,13,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406105 : Forces 13 101 15 [1,5,14,2,0,11,9,10,13,8,4,3] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step406106 : Forces 13 101 15 [1,5,0,2,14,11,9,10,13,8,4,3] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step353479 : Forces 13 101 14 [1,5,0,2,0,11,9,10,13,8,4,3] [] Required := by
  refine splitGap ?_ step406104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406105⟩, True.intro⟩, step406106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263089 : Forces 13 101 13 [1,5,0,2,0,11,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step353476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353477⟩, True.intro⟩, step353478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174989 : Forces 13 101 12 [1,5,0,2,0,11,9,10,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263089
  decide +kernel

theorem step174990 : Forces 13 101 12 [1,5,0,2,0,0,9,10,11,8,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108407 : Forces 13 101 11 [1,5,0,2,0,0,9,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step174986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174987⟩, True.intro⟩, step174988⟩, step174989⟩, True.intro⟩, True.intro⟩, step174990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174991 : Forces 13 101 12 [1,5,0,2,0,0,9,0,10,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step174992 : Forces 13 101 12 [1,5,11,2,0,0,9,0,10,8,4,3] [] Required := by
  refine collision 1 4 8 10 18 ?_
  decide +kernel

theorem step174993 : Forces 13 101 12 [1,5,0,2,11,0,9,0,10,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step353480 : Forces 13 101 14 [1,5,0,2,0,11,9,0,10,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step353481 : Forces 13 101 14 [1,5,13,2,0,11,9,0,10,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353482 : Forces 13 101 14 [1,5,0,2,13,11,9,0,10,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353483 : Forces 13 101 14 [1,5,0,2,0,11,9,13,10,8,4,3] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step263090 : Forces 13 101 13 [1,5,0,2,0,11,9,0,10,8,4,3] [] Required := by
  refine splitGap ?_ step353480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353481⟩, True.intro⟩, step353482⟩, True.intro⟩, True.intro⟩, step353483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174994 : Forces 13 101 12 [1,5,0,2,0,11,9,0,10,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263090
  decide +kernel

theorem step174995 : Forces 13 101 12 [1,5,0,2,0,0,9,11,10,8,4,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step108408 : Forces 13 101 11 [1,5,0,2,0,0,9,0,10,8,4,3] [] Required := by
  refine splitGap ?_ step174991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174992⟩, True.intro⟩, step174993⟩, step174994⟩, True.intro⟩, step174995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56385 : Forces 13 101 10 [1,5,0,2,0,0,9,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step108403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108404⟩, True.intro⟩, step108405⟩, step108406⟩, True.intro⟩, step108407⟩, step108408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108409 : Forces 13 101 11 [1,5,0,2,0,0,0,9,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step108410 : Forces 13 101 11 [1,5,10,2,0,0,0,9,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108411 : Forces 13 101 11 [1,5,0,2,10,0,0,9,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step174996 : Forces 13 101 12 [1,5,0,2,0,10,0,9,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174997 : Forces 13 101 12 [1,5,11,2,0,10,0,9,0,8,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x192d282241cc3462902946),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step174998 : Forces 13 101 12 [1,5,0,2,11,10,0,9,0,8,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1725282239cc24418820c2),(3333,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step353484 : Forces 13 101 14 [1,5,0,2,0,10,11,9,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353485 : Forces 13 101 14 [1,5,13,2,0,10,11,9,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353486 : Forces 13 101 14 [1,5,0,2,13,10,11,9,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353487 : Forces 13 101 14 [1,5,0,2,0,10,11,9,13,8,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step263091 : Forces 13 101 13 [1,5,0,2,0,10,11,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step353484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353485⟩, True.intro⟩, step353486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174999 : Forces 13 101 12 [1,5,0,2,0,10,11,9,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263091
  decide +kernel

theorem step175000 : Forces 13 101 12 [1,5,0,2,0,10,0,9,11,8,4,3] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step108412 : Forces 13 101 11 [1,5,0,2,0,10,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step174996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174997⟩, True.intro⟩, step174998⟩, True.intro⟩, step174999⟩, True.intro⟩, step175000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175001 : Forces 13 101 12 [1,5,0,2,0,0,10,9,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step175002 : Forces 13 101 12 [1,5,11,2,0,0,10,9,0,8,4,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step406107 : Forces 13 101 15 [1,5,0,2,11,0,10,9,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406108 : Forces 13 101 15 [1,5,14,2,11,0,10,9,0,8,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step444797 : Forces 13 101 17 [1,5,0,2,11,14,10,9,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444798 : Forces 13 101 17 [1,5,16,2,11,14,10,9,0,8,4,3] [] Required := by
  refine collision 0 4 5 7 24 ?_
  decide +kernel

theorem step444799 : Forces 13 101 17 [1,5,0,2,11,14,10,9,16,8,4,3] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step433063 : Forces 13 101 16 [1,5,0,2,11,14,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step444797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406109 : Forces 13 101 15 [1,5,0,2,11,14,10,9,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433063
  decide +kernel

theorem step406110 : Forces 13 101 15 [1,5,0,2,11,0,10,9,14,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step353488 : Forces 13 101 14 [1,5,0,2,11,0,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step406107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406108⟩, True.intro⟩, True.intro⟩, step406109⟩, True.intro⟩, True.intro⟩, step406110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263092 : Forces 13 101 13 [1,5,0,2,11,0,10,9,0,8,4,3] [] Required := by
  refine advance 3 5 ?_ step353488
  decide +kernel

theorem step175003 : Forces 13 101 12 [1,5,0,2,11,0,10,9,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263092
  decide +kernel

theorem step353489 : Forces 13 101 14 [1,5,0,2,0,11,10,9,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353490 : Forces 13 101 14 [1,5,13,2,0,11,10,9,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353491 : Forces 13 101 14 [1,5,0,2,13,11,10,9,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353492 : Forces 13 101 14 [1,5,0,2,0,11,10,9,13,8,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step263093 : Forces 13 101 13 [1,5,0,2,0,11,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step353489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353490⟩, True.intro⟩, step353491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175004 : Forces 13 101 12 [1,5,0,2,0,11,10,9,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263093
  decide +kernel

theorem step175005 : Forces 13 101 12 [1,5,0,2,0,0,10,9,11,8,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108413 : Forces 13 101 11 [1,5,0,2,0,0,10,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step175001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175002⟩, True.intro⟩, step175003⟩, step175004⟩, True.intro⟩, True.intro⟩, step175005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108414 : Forces 13 101 11 [1,5,0,2,0,0,0,9,10,8,4,3] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step56386 : Forces 13 101 10 [1,5,0,2,0,0,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step108409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108410⟩, True.intro⟩, step108411⟩, step108412⟩, step108413⟩, True.intro⟩, step108414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56387 : Forces 13 101 10 [1,5,0,2,0,0,0,0,9,8,4,3] [] Required := by
  refine priced 7 [(1,p 0xba689e39482c418820c2)] ?_
  decide +kernel

theorem step25488 : Forces 13 101 9 [1,5,0,2,0,0,0,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step56381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56382⟩, True.intro⟩, step56383⟩, step56384⟩, step56385⟩, step56386⟩, step56387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1714 : Forces 13 101 6 [1,0,5,2,0,0,0,0,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step1715 : Forces 13 101 6 [1,0,0,2,5,0,0,0,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

end Pure13L101
