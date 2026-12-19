import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45564 : Forces 13 101 9 [2,1,0,7,0,0,0,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step45565 : Forces 13 101 9 [2,1,8,7,0,0,0,0,6,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157297 : Forces 13 101 11 [2,1,0,7,8,0,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step157298 : Forces 13 101 11 [2,1,10,7,8,0,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step239911 : Forces 13 101 12 [2,1,0,7,8,10,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step239912 : Forces 13 101 12 [2,1,11,7,8,10,0,0,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step335353 : Forces 13 101 13 [2,1,0,7,8,10,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335354 : Forces 13 101 13 [2,1,12,7,8,10,11,0,6,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step335355 : Forces 13 101 13 [2,1,0,7,8,10,11,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335356 : Forces 13 101 13 [2,1,0,7,8,10,11,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239913 : Forces 13 101 12 [2,1,0,7,8,10,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335355⟩, True.intro⟩, step335356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239914 : Forces 13 101 12 [2,1,0,7,8,10,0,11,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335357 : Forces 13 101 13 [2,1,0,7,8,10,0,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step335358 : Forces 13 101 13 [2,1,12,7,8,10,0,0,6,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step335359 : Forces 13 101 13 [2,1,0,7,8,10,12,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step335360 : Forces 13 101 13 [2,1,0,7,8,10,0,12,6,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239915 : Forces 13 101 12 [2,1,0,7,8,10,0,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step335357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335359⟩, step335360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157299 : Forces 13 101 11 [2,1,0,7,8,10,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239913⟩, step239914⟩, True.intro⟩, step239915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239916 : Forces 13 101 12 [2,1,0,7,8,0,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239917 : Forces 13 101 12 [2,1,11,7,8,0,10,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step335361 : Forces 13 101 13 [2,1,0,7,8,11,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335362 : Forces 13 101 13 [2,1,12,7,8,11,10,0,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step396949 : Forces 13 101 14 [2,1,0,7,8,11,10,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396950 : Forces 13 101 14 [2,1,13,7,8,11,10,12,6,0,5,4] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step396951 : Forces 13 101 14 [2,1,0,7,8,11,10,12,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step335363 : Forces 13 101 13 [2,1,0,7,8,11,10,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step396949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335364 : Forces 13 101 13 [2,1,0,7,8,11,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239918 : Forces 13 101 12 [2,1,0,7,8,11,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335363⟩, True.intro⟩, step335364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239919 : Forces 13 101 12 [2,1,0,7,8,0,10,11,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step239920 : Forces 13 101 12 [2,1,0,7,8,0,10,0,6,11,5,4] [] Required := by
  refine priced 10000 [(741,p 0x32520e4c731439882c518828c2),(370,p 0x2e4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step157300 : Forces 13 101 11 [2,1,0,7,8,0,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239917⟩, True.intro⟩, True.intro⟩, step239918⟩, True.intro⟩, step239919⟩, True.intro⟩, step239920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157301 : Forces 13 101 11 [2,1,0,7,8,0,0,10,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step157302 : Forces 13 101 11 [2,1,0,7,8,0,0,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93732 : Forces 13 101 10 [2,1,0,7,8,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157298⟩, True.intro⟩, True.intro⟩, step157299⟩, step157300⟩, step157301⟩, True.intro⟩, step157302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45566 : Forces 13 101 9 [2,1,0,7,8,0,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93732
  decide +kernel

theorem step157303 : Forces 13 101 11 [2,1,0,7,0,8,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157304 : Forces 13 101 11 [2,1,10,7,0,8,0,0,6,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step239921 : Forces 13 101 12 [2,1,0,7,10,8,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step239922 : Forces 13 101 12 [2,1,11,7,10,8,0,0,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step335365 : Forces 13 101 13 [2,1,0,7,10,8,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335366 : Forces 13 101 13 [2,1,12,7,10,8,11,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step335367 : Forces 13 101 13 [2,1,0,7,10,8,11,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335368 : Forces 13 101 13 [2,1,0,7,10,8,11,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step239923 : Forces 13 101 12 [2,1,0,7,10,8,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335367⟩, True.intro⟩, step335368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239924 : Forces 13 101 12 [2,1,0,7,10,8,0,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step239925 : Forces 13 101 12 [2,1,0,7,10,8,0,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step157305 : Forces 13 101 11 [2,1,0,7,10,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239923⟩, step239924⟩, True.intro⟩, step239925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239926 : Forces 13 101 12 [2,1,0,7,0,8,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239927 : Forces 13 101 12 [2,1,11,7,0,8,10,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step239928 : Forces 13 101 12 [2,1,0,7,11,8,10,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335369 : Forces 13 101 13 [2,1,0,7,0,8,10,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335370 : Forces 13 101 13 [2,1,12,7,0,8,10,11,6,0,5,4] [] Required := by
  refine priced 10001 [(833,p 0x19314914a40f18a40a51852882942),(834,p 0x192d491a3148)] ?_
  decide +kernel

theorem step335371 : Forces 13 101 13 [2,1,0,7,12,8,10,11,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335372 : Forces 13 101 13 [2,1,0,7,0,8,10,11,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step239929 : Forces 13 101 12 [2,1,0,7,0,8,10,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step335369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335370⟩, True.intro⟩, step335371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239930 : Forces 13 101 12 [2,1,0,7,0,8,10,0,6,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157306 : Forces 13 101 11 [2,1,0,7,0,8,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239927⟩, True.intro⟩, step239928⟩, True.intro⟩, True.intro⟩, step239929⟩, True.intro⟩, step239930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239931 : Forces 13 101 12 [2,1,0,7,0,8,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239932 : Forces 13 101 12 [2,1,11,7,0,8,0,10,6,0,5,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step335373 : Forces 13 101 13 [2,1,0,7,11,8,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335374 : Forces 13 101 13 [2,1,12,7,11,8,0,10,6,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step396952 : Forces 13 101 14 [2,1,0,7,11,8,12,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396953 : Forces 13 101 14 [2,1,13,7,11,8,12,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step396954 : Forces 13 101 14 [2,1,0,7,11,8,12,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step335375 : Forces 13 101 13 [2,1,0,7,11,8,12,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step396952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335376 : Forces 13 101 13 [2,1,0,7,11,8,0,10,6,12,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step239933 : Forces 13 101 12 [2,1,0,7,11,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335375⟩, True.intro⟩, True.intro⟩, step335376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335377 : Forces 13 101 13 [2,1,0,7,0,8,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335378 : Forces 13 101 13 [2,1,12,7,0,8,11,10,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step335379 : Forces 13 101 13 [2,1,0,7,12,8,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335380 : Forces 13 101 13 [2,1,0,7,0,8,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step239934 : Forces 13 101 12 [2,1,0,7,0,8,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335378⟩, True.intro⟩, step335379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239935 : Forces 13 101 12 [2,1,0,7,0,8,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157307 : Forces 13 101 11 [2,1,0,7,0,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step239931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239932⟩, True.intro⟩, step239933⟩, True.intro⟩, step239934⟩, True.intro⟩, True.intro⟩, step239935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157308 : Forces 13 101 11 [2,1,0,7,0,8,0,0,6,10,5,4] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e314824418820c2),(1111,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step93733 : Forces 13 101 10 [2,1,0,7,0,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157304⟩, True.intro⟩, step157305⟩, True.intro⟩, step157306⟩, step157307⟩, True.intro⟩, step157308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45567 : Forces 13 101 9 [2,1,0,7,0,8,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93733
  decide +kernel

theorem step157309 : Forces 13 101 11 [2,1,0,7,0,0,8,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157310 : Forces 13 101 11 [2,1,10,7,0,0,8,0,6,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step239936 : Forces 13 101 12 [2,1,0,7,10,0,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239937 : Forces 13 101 12 [2,1,11,7,10,0,8,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step335381 : Forces 13 101 13 [2,1,0,7,10,11,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335382 : Forces 13 101 13 [2,1,12,7,10,11,8,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step396955 : Forces 13 101 14 [2,1,0,7,10,11,8,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396956 : Forces 13 101 14 [2,1,13,7,10,11,8,12,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step396957 : Forces 13 101 14 [2,1,0,7,10,11,8,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step335383 : Forces 13 101 13 [2,1,0,7,10,11,8,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step396955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335384 : Forces 13 101 13 [2,1,0,7,10,11,8,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239938 : Forces 13 101 12 [2,1,0,7,10,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step335381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335383⟩, True.intro⟩, step335384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239939 : Forces 13 101 12 [2,1,0,7,10,0,8,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step239940 : Forces 13 101 12 [2,1,0,7,10,0,8,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step157311 : Forces 13 101 11 [2,1,0,7,10,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239937⟩, True.intro⟩, True.intro⟩, step239938⟩, True.intro⟩, step239939⟩, True.intro⟩, step239940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239941 : Forces 13 101 12 [2,1,0,7,0,10,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239942 : Forces 13 101 12 [2,1,11,7,0,10,8,0,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step239943 : Forces 13 101 12 [2,1,0,7,11,10,8,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335385 : Forces 13 101 13 [2,1,0,7,0,10,8,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335386 : Forces 13 101 13 [2,1,12,7,0,10,8,11,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step335387 : Forces 13 101 13 [2,1,0,7,12,10,8,11,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step335388 : Forces 13 101 13 [2,1,0,7,0,10,8,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239944 : Forces 13 101 12 [2,1,0,7,0,10,8,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step335385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335386⟩, True.intro⟩, step335387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239945 : Forces 13 101 12 [2,1,0,7,0,10,8,0,6,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157312 : Forces 13 101 11 [2,1,0,7,0,10,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step239941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239942⟩, True.intro⟩, step239943⟩, True.intro⟩, True.intro⟩, step239944⟩, True.intro⟩, step239945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239946 : Forces 13 101 12 [2,1,0,7,0,0,8,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239947 : Forces 13 101 12 [2,1,11,7,0,0,8,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step239948 : Forces 13 101 12 [2,1,0,7,11,0,8,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335389 : Forces 13 101 13 [2,1,0,7,0,11,8,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335390 : Forces 13 101 13 [2,1,12,7,0,11,8,10,6,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step335391 : Forces 13 101 13 [2,1,0,7,12,11,8,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step335392 : Forces 13 101 13 [2,1,0,7,0,11,8,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step239949 : Forces 13 101 12 [2,1,0,7,0,11,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step335389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335390⟩, True.intro⟩, step335391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239950 : Forces 13 101 12 [2,1,0,7,0,0,8,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157313 : Forces 13 101 11 [2,1,0,7,0,0,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step239946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239947⟩, True.intro⟩, step239948⟩, step239949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157314 : Forces 13 101 11 [2,1,0,7,0,0,8,0,6,10,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c79e314824418820c2),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step93734 : Forces 13 101 10 [2,1,0,7,0,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step157309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157310⟩, True.intro⟩, step157311⟩, step157312⟩, True.intro⟩, step157313⟩, True.intro⟩, step157314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45568 : Forces 13 101 9 [2,1,0,7,0,0,8,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93734
  decide +kernel

theorem step157315 : Forces 13 101 11 [2,1,0,7,0,0,0,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step157316 : Forces 13 101 11 [2,1,10,7,0,0,0,8,6,0,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904d13462902946),(4445,p 0x79a294a)] ?_
  decide +kernel

theorem step157317 : Forces 13 101 11 [2,1,0,7,10,0,0,8,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step239951 : Forces 13 101 12 [2,1,0,7,0,10,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239952 : Forces 13 101 12 [2,1,11,7,0,10,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step239953 : Forces 13 101 12 [2,1,0,7,11,10,0,8,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335393 : Forces 13 101 13 [2,1,0,7,0,10,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335394 : Forces 13 101 13 [2,1,12,7,0,10,11,8,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step335395 : Forces 13 101 13 [2,1,0,7,12,10,11,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step335396 : Forces 13 101 13 [2,1,0,7,0,10,11,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239954 : Forces 13 101 12 [2,1,0,7,0,10,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335394⟩, True.intro⟩, step335395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239955 : Forces 13 101 12 [2,1,0,7,0,10,0,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157318 : Forces 13 101 11 [2,1,0,7,0,10,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step239951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239952⟩, True.intro⟩, step239953⟩, True.intro⟩, step239954⟩, True.intro⟩, True.intro⟩, step239955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239956 : Forces 13 101 12 [2,1,0,7,0,0,10,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239957 : Forces 13 101 12 [2,1,11,7,0,0,10,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step239958 : Forces 13 101 12 [2,1,0,7,11,0,10,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335397 : Forces 13 101 13 [2,1,0,7,0,11,10,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335398 : Forces 13 101 13 [2,1,12,7,0,11,10,8,6,0,5,4] [] Required := by
  refine priced 10001 [(833,p 0x19314914a40f18a40a51852882942),(834,p 0x192d491a3148)] ?_
  decide +kernel

theorem step396958 : Forces 13 101 14 [2,1,0,7,12,11,10,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396959 : Forces 13 101 14 [2,1,13,7,12,11,10,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step396960 : Forces 13 101 14 [2,1,0,7,12,11,10,8,6,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step335399 : Forces 13 101 13 [2,1,0,7,12,11,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step396958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335400 : Forces 13 101 13 [2,1,0,7,0,11,10,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239959 : Forces 13 101 12 [2,1,0,7,0,11,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step335397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335398⟩, True.intro⟩, step335399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239960 : Forces 13 101 12 [2,1,0,7,0,0,10,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157319 : Forces 13 101 11 [2,1,0,7,0,0,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step239956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239957⟩, True.intro⟩, step239958⟩, step239959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157320 : Forces 13 101 11 [2,1,0,7,0,0,0,8,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93735 : Forces 13 101 10 [2,1,0,7,0,0,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step157315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157316⟩, True.intro⟩, step157317⟩, step157318⟩, step157319⟩, True.intro⟩, True.intro⟩, step157320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45569 : Forces 13 101 9 [2,1,0,7,0,0,0,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93735
  decide +kernel

theorem step45570 : Forces 13 101 9 [2,1,0,7,0,0,0,0,6,8,5,4] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20074 : Forces 13 101 8 [2,1,0,7,0,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step45564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45565⟩, True.intro⟩, step45566⟩, step45567⟩, step45568⟩, step45569⟩, True.intro⟩, step45570⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
