import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75836 : Forces 13 101 10 [1,4,0,7,3,0,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step75837 : Forces 13 101 10 [1,4,9,7,3,0,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step75838 : Forces 13 101 10 [1,4,0,7,3,9,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(323,p 0x32cb2990730839441c834618830c2),(107,p 0x32cb2990730839439c834618830c2),(323,p 0x32caa990730839439c834618830c2),(107,p 0x32caa88e730739439c82c518828c2),(3118,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step75839 : Forces 13 101 10 [1,4,0,7,3,0,9,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831439882c518828c2),(1,p 0x154c8420318c),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step212464 : Forces 13 101 12 [1,4,0,7,3,0,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step212465 : Forces 13 101 12 [1,4,11,7,3,0,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step212466 : Forces 13 101 12 [1,4,0,7,3,11,0,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1964b4a0990730839439c834518828c2),(2,p 0x5494a439ce)] ?_
  decide +kernel

theorem step305109 : Forces 13 101 13 [1,4,0,7,3,0,11,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305110 : Forces 13 101 13 [1,4,12,7,3,0,11,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step305111 : Forces 13 101 13 [1,4,0,7,3,12,11,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step378093 : Forces 13 101 14 [1,4,0,7,3,0,11,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378094 : Forces 13 101 14 [1,4,13,7,3,0,11,9,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step418861 : Forces 13 101 15 [1,4,0,7,3,13,11,9,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418862 : Forces 13 101 15 [1,4,14,7,3,13,11,9,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step418863 : Forces 13 101 15 [1,4,0,7,3,13,11,9,12,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step378095 : Forces 13 101 14 [1,4,0,7,3,13,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step418861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378096 : Forces 13 101 14 [1,4,0,7,3,0,11,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305112 : Forces 13 101 13 [1,4,0,7,3,0,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step378093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378094⟩, True.intro⟩, True.intro⟩, step378095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305113 : Forces 13 101 13 [1,4,0,7,3,0,11,9,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212467 : Forces 13 101 12 [1,4,0,7,3,0,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step305109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305110⟩, True.intro⟩, True.intro⟩, step305111⟩, True.intro⟩, True.intro⟩, step305112⟩, step305113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305114 : Forces 13 101 13 [1,4,0,7,3,0,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step305115 : Forces 13 101 13 [1,4,12,7,3,0,0,9,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step378097 : Forces 13 101 14 [1,4,0,7,3,12,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378098 : Forces 13 101 14 [1,4,13,7,3,12,0,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step378099 : Forces 13 101 14 [1,4,0,7,3,12,13,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step378100 : Forces 13 101 14 [1,4,0,7,3,12,0,9,11,13,6,2] [] Required := by
  refine priced 10 [(1,p 0x990730839439c834518828c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step305116 : Forces 13 101 13 [1,4,0,7,3,12,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step378097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378099⟩, True.intro⟩, True.intro⟩, step378100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378101 : Forces 13 101 14 [1,4,0,7,3,0,12,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378102 : Forces 13 101 14 [1,4,13,7,3,0,12,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step418864 : Forces 13 101 15 [1,4,0,7,3,13,12,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418865 : Forces 13 101 15 [1,4,14,7,3,13,12,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step418866 : Forces 13 101 15 [1,4,0,7,3,13,12,9,11,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step378103 : Forces 13 101 14 [1,4,0,7,3,13,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step418864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378104 : Forces 13 101 14 [1,4,0,7,3,0,12,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305117 : Forces 13 101 13 [1,4,0,7,3,0,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step378101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378102⟩, True.intro⟩, True.intro⟩, step378103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305118 : Forces 13 101 13 [1,4,0,7,3,0,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212468 : Forces 13 101 12 [1,4,0,7,3,0,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step305114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305115⟩, True.intro⟩, True.intro⟩, step305116⟩, step305117⟩, True.intro⟩, True.intro⟩, step305118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305119 : Forces 13 101 13 [1,4,0,7,3,0,0,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step305120 : Forces 13 101 13 [1,4,12,7,3,0,0,9,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step378105 : Forces 13 101 14 [1,4,0,7,3,12,0,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step378106 : Forces 13 101 14 [1,4,13,7,3,12,0,9,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378107 : Forces 13 101 14 [1,4,0,7,3,12,13,9,0,11,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step378108 : Forces 13 101 14 [1,4,0,7,3,12,0,9,13,11,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step305121 : Forces 13 101 13 [1,4,0,7,3,12,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step378105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378107⟩, True.intro⟩, step378108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378109 : Forces 13 101 14 [1,4,0,7,3,0,12,9,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378110 : Forces 13 101 14 [1,4,13,7,3,0,12,9,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418867 : Forces 13 101 15 [1,4,0,7,3,13,12,9,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418868 : Forces 13 101 15 [1,4,14,7,3,13,12,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418869 : Forces 13 101 15 [1,4,0,7,3,13,12,9,14,11,6,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step378111 : Forces 13 101 14 [1,4,0,7,3,13,12,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step418867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418870 : Forces 13 101 15 [1,4,0,7,3,0,12,9,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418871 : Forces 13 101 15 [1,4,14,7,3,0,12,9,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418872 : Forces 13 101 15 [1,4,0,7,3,14,12,9,13,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step378112 : Forces 13 101 14 [1,4,0,7,3,0,12,9,13,11,6,2] [] Required := by
  refine splitGap ?_ step418870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418871⟩, True.intro⟩, True.intro⟩, step418872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305122 : Forces 13 101 13 [1,4,0,7,3,0,12,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step378109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378110⟩, True.intro⟩, True.intro⟩, step378111⟩, True.intro⟩, True.intro⟩, step378112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378113 : Forces 13 101 14 [1,4,0,7,3,0,0,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step378114 : Forces 13 101 14 [1,4,13,7,3,0,0,9,12,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378115 : Forces 13 101 14 [1,4,0,7,3,13,0,9,12,11,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step418873 : Forces 13 101 15 [1,4,0,7,3,0,13,9,12,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418874 : Forces 13 101 15 [1,4,14,7,3,0,13,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418875 : Forces 13 101 15 [1,4,0,7,3,14,13,9,12,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step378116 : Forces 13 101 14 [1,4,0,7,3,0,13,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step418873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418874⟩, True.intro⟩, True.intro⟩, step418875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305123 : Forces 13 101 13 [1,4,0,7,3,0,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step378113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378114⟩, True.intro⟩, True.intro⟩, step378115⟩, step378116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212469 : Forces 13 101 12 [1,4,0,7,3,0,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step305119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305120⟩, True.intro⟩, True.intro⟩, step305121⟩, step305122⟩, True.intro⟩, step305123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135813 : Forces 13 101 11 [1,4,0,7,3,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step212464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212465⟩, True.intro⟩, True.intro⟩, step212466⟩, step212467⟩, True.intro⟩, step212468⟩, step212469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75840 : Forces 13 101 10 [1,4,0,7,3,0,0,9,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step135813
  decide +kernel

theorem step212470 : Forces 13 101 12 [1,4,0,7,3,0,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step212471 : Forces 13 101 12 [1,4,11,7,3,0,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step212472 : Forces 13 101 12 [1,4,0,7,3,11,0,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730839439c834518828c2),(2,p 0x294a2239ce)] ?_
  decide +kernel

theorem step305124 : Forces 13 101 13 [1,4,0,7,3,0,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305125 : Forces 13 101 13 [1,4,12,7,3,0,11,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step305126 : Forces 13 101 13 [1,4,0,7,3,12,11,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629254941c420c2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step378117 : Forces 13 101 14 [1,4,0,7,3,0,11,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378118 : Forces 13 101 14 [1,4,13,7,3,0,11,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 8 23 ?_
  decide +kernel

theorem step378119 : Forces 13 101 14 [1,4,0,7,3,13,11,12,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step378120 : Forces 13 101 14 [1,4,0,7,3,0,11,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step305127 : Forces 13 101 13 [1,4,0,7,3,0,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step378117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378118⟩, True.intro⟩, True.intro⟩, step378119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305128 : Forces 13 101 13 [1,4,0,7,3,0,11,0,9,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step212473 : Forces 13 101 12 [1,4,0,7,3,0,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305125⟩, True.intro⟩, True.intro⟩, step305126⟩, True.intro⟩, step305127⟩, True.intro⟩, step305128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305129 : Forces 13 101 13 [1,4,0,7,3,0,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step305130 : Forces 13 101 13 [1,4,12,7,3,0,0,11,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step378121 : Forces 13 101 14 [1,4,0,7,3,12,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378122 : Forces 13 101 14 [1,4,13,7,3,12,0,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step418876 : Forces 13 101 15 [1,4,0,7,3,12,13,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418877 : Forces 13 101 15 [1,4,14,7,3,12,13,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 8 24 ?_
  decide +kernel

theorem step418878 : Forces 13 101 15 [1,4,0,7,3,12,13,11,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378123 : Forces 13 101 14 [1,4,0,7,3,12,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step418876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378124 : Forces 13 101 14 [1,4,0,7,3,12,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step305131 : Forces 13 101 13 [1,4,0,7,3,12,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step378121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378123⟩, True.intro⟩, True.intro⟩, step378124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378125 : Forces 13 101 14 [1,4,0,7,3,0,12,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378126 : Forces 13 101 14 [1,4,13,7,3,0,12,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step378127 : Forces 13 101 14 [1,4,0,7,3,13,12,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step418879 : Forces 13 101 15 [1,4,0,7,3,0,12,11,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418880 : Forces 13 101 15 [1,4,14,7,3,0,12,11,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step438738 : Forces 13 101 16 [1,4,0,7,3,14,12,11,9,13,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step438739 : Forces 13 101 16 [1,4,15,7,3,14,12,11,9,13,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step418881 : Forces 13 101 15 [1,4,0,7,3,14,12,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step438738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378128 : Forces 13 101 14 [1,4,0,7,3,0,12,11,9,13,6,2] [] Required := by
  refine splitGap ?_ step418879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418880⟩, True.intro⟩, True.intro⟩, step418881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305132 : Forces 13 101 13 [1,4,0,7,3,0,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step378125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378126⟩, True.intro⟩, True.intro⟩, step378127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305133 : Forces 13 101 13 [1,4,0,7,3,0,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212474 : Forces 13 101 12 [1,4,0,7,3,0,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step305129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305130⟩, True.intro⟩, True.intro⟩, step305131⟩, step305132⟩, True.intro⟩, True.intro⟩, step305133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212475 : Forces 13 101 12 [1,4,0,7,3,0,0,0,9,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x5533c731439882c518828c2),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step135814 : Forces 13 101 11 [1,4,0,7,3,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step212470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212471⟩, True.intro⟩, True.intro⟩, step212472⟩, step212473⟩, step212474⟩, True.intro⟩, step212475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75841 : Forces 13 101 10 [1,4,0,7,3,0,0,0,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step135814
  decide +kernel

theorem step212476 : Forces 13 101 12 [1,4,0,7,3,0,0,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step212477 : Forces 13 101 12 [1,4,11,7,3,0,0,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212478 : Forces 13 101 12 [1,4,0,7,3,11,0,0,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0xcae990730839439c834518828c2),(2,p 0x9a239ce)] ?_
  decide +kernel

theorem step305134 : Forces 13 101 13 [1,4,0,7,3,0,11,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305135 : Forces 13 101 13 [1,4,12,7,3,0,11,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305136 : Forces 13 101 13 [1,4,0,7,3,12,11,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step378129 : Forces 13 101 14 [1,4,0,7,3,0,11,12,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378130 : Forces 13 101 14 [1,4,13,7,3,0,11,12,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step378131 : Forces 13 101 14 [1,4,0,7,3,13,11,12,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step418882 : Forces 13 101 15 [1,4,0,7,3,0,11,12,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418883 : Forces 13 101 15 [1,4,14,7,3,0,11,12,13,9,6,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step418884 : Forces 13 101 15 [1,4,0,7,3,14,11,12,13,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378132 : Forces 13 101 14 [1,4,0,7,3,0,11,12,13,9,6,2] [] Required := by
  refine splitGap ?_ step418882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418883⟩, True.intro⟩, True.intro⟩, step418884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305137 : Forces 13 101 13 [1,4,0,7,3,0,11,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step378129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378130⟩, True.intro⟩, True.intro⟩, step378131⟩, True.intro⟩, True.intro⟩, step378132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305138 : Forces 13 101 13 [1,4,0,7,3,0,11,0,12,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step212479 : Forces 13 101 12 [1,4,0,7,3,0,11,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step305134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305135⟩, True.intro⟩, True.intro⟩, step305136⟩, True.intro⟩, step305137⟩, step305138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305139 : Forces 13 101 13 [1,4,0,7,3,0,0,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step305140 : Forces 13 101 13 [1,4,12,7,3,0,0,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305141 : Forces 13 101 13 [1,4,0,7,3,12,0,11,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step378133 : Forces 13 101 14 [1,4,0,7,3,0,12,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378134 : Forces 13 101 14 [1,4,13,7,3,0,12,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step378135 : Forces 13 101 14 [1,4,0,7,3,13,12,11,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step418885 : Forces 13 101 15 [1,4,0,7,3,0,12,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418886 : Forces 13 101 15 [1,4,14,7,3,0,12,11,13,9,6,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step418887 : Forces 13 101 15 [1,4,0,7,3,14,12,11,13,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378136 : Forces 13 101 14 [1,4,0,7,3,0,12,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step418885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418886⟩, True.intro⟩, True.intro⟩, step418887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305142 : Forces 13 101 13 [1,4,0,7,3,0,12,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step378133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378134⟩, True.intro⟩, True.intro⟩, step378135⟩, True.intro⟩, True.intro⟩, step378136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378137 : Forces 13 101 14 [1,4,0,7,3,0,0,11,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step378138 : Forces 13 101 14 [1,4,13,7,3,0,0,11,12,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step378139 : Forces 13 101 14 [1,4,0,7,3,13,0,11,12,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step418888 : Forces 13 101 15 [1,4,0,7,3,0,13,11,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418889 : Forces 13 101 15 [1,4,14,7,3,0,13,11,12,9,6,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step418890 : Forces 13 101 15 [1,4,0,7,3,14,13,11,12,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378140 : Forces 13 101 14 [1,4,0,7,3,0,13,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step418888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418889⟩, True.intro⟩, True.intro⟩, step418890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305143 : Forces 13 101 13 [1,4,0,7,3,0,0,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step378137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378138⟩, True.intro⟩, True.intro⟩, step378139⟩, step378140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212480 : Forces 13 101 12 [1,4,0,7,3,0,0,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step305139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305140⟩, True.intro⟩, True.intro⟩, step305141⟩, step305142⟩, True.intro⟩, step305143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212481 : Forces 13 101 12 [1,4,0,7,3,0,0,0,11,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x5533c731439882c518828c2),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step135815 : Forces 13 101 11 [1,4,0,7,3,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step212476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212477⟩, True.intro⟩, True.intro⟩, step212478⟩, step212479⟩, step212480⟩, step212481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75842 : Forces 13 101 10 [1,4,0,7,3,0,0,0,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step135815
  decide +kernel

theorem step35672 : Forces 13 101 9 [1,4,0,7,3,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step75836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75837⟩, True.intro⟩, True.intro⟩, step75838⟩, step75839⟩, step75840⟩, step75841⟩, step75842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15882 : Forces 13 101 8 [1,4,0,7,3,0,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35672
  decide +kernel

end Pure13L101
