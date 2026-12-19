import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step71635 : Forces 13 101 10 [1,3,0,0,0,0,0,7,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step71636 : Forces 13 101 10 [1,3,9,0,0,0,0,7,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step129928 : Forces 13 101 11 [1,3,0,9,0,0,0,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step129929 : Forces 13 101 11 [1,3,10,9,0,0,0,7,5,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x19314918a4134cf18a40a51852882942),(555,p 0x32629231482679a2948),(3889,p 0x79a294a)] ?_
  decide +kernel

theorem step204984 : Forces 13 101 12 [1,3,0,9,10,0,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step204985 : Forces 13 101 12 [1,3,11,9,10,0,0,7,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step373349 : Forces 13 101 14 [1,3,0,9,10,11,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416250 : Forces 13 101 15 [1,3,13,9,10,11,0,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416251 : Forces 13 101 15 [1,3,13,9,10,11,14,7,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step416252 : Forces 13 101 15 [1,3,13,9,10,11,0,7,5,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step373350 : Forces 13 101 14 [1,3,13,9,10,11,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416251⟩, True.intro⟩, True.intro⟩, step416252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416253 : Forces 13 101 15 [1,3,0,9,10,11,13,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416254 : Forces 13 101 15 [1,3,14,9,10,11,13,7,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step416255 : Forces 13 101 15 [1,3,0,9,10,11,13,7,5,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step373351 : Forces 13 101 14 [1,3,0,9,10,11,13,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373352 : Forces 13 101 14 [1,3,0,9,10,11,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step296142 : Forces 13 101 13 [1,3,0,9,10,11,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373351⟩, True.intro⟩, True.intro⟩, step373352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204986 : Forces 13 101 12 [1,3,0,9,10,11,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296142
  decide +kernel

theorem step373353 : Forces 13 101 14 [1,3,0,9,10,0,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step416256 : Forces 13 101 15 [1,3,13,9,10,0,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step416257 : Forces 13 101 15 [1,3,13,9,10,14,11,7,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step416258 : Forces 13 101 15 [1,3,13,9,10,0,11,7,5,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step373354 : Forces 13 101 14 [1,3,13,9,10,0,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373355 : Forces 13 101 14 [1,3,0,9,10,13,11,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step373356 : Forces 13 101 14 [1,3,0,9,10,0,11,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step296143 : Forces 13 101 13 [1,3,0,9,10,0,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373354⟩, True.intro⟩, True.intro⟩, step373355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204987 : Forces 13 101 12 [1,3,0,9,10,0,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296143
  decide +kernel

theorem step204988 : Forces 13 101 12 [1,3,0,9,10,0,0,7,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step129930 : Forces 13 101 11 [1,3,0,9,10,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step204984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204985⟩, True.intro⟩, True.intro⟩, step204986⟩, step204987⟩, True.intro⟩, True.intro⟩, step204988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204989 : Forces 13 101 12 [1,3,0,9,0,10,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step373357 : Forces 13 101 14 [1,3,11,9,0,10,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step373358 : Forces 13 101 14 [1,3,11,9,13,10,0,7,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step373359 : Forces 13 101 14 [1,3,11,9,0,10,13,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step373360 : Forces 13 101 14 [1,3,11,9,0,10,0,7,5,13,6,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step296144 : Forces 13 101 13 [1,3,11,9,0,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373358⟩, True.intro⟩, step373359⟩, True.intro⟩, True.intro⟩, step373360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204990 : Forces 13 101 12 [1,3,11,9,0,10,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296144
  decide +kernel

theorem step373361 : Forces 13 101 14 [1,3,0,9,11,10,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416259 : Forces 13 101 15 [1,3,13,9,11,10,0,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416260 : Forces 13 101 15 [1,3,13,9,11,10,14,7,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step416261 : Forces 13 101 15 [1,3,13,9,11,10,0,7,5,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step373362 : Forces 13 101 14 [1,3,13,9,11,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416260⟩, True.intro⟩, True.intro⟩, step416261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373363 : Forces 13 101 14 [1,3,0,9,11,10,13,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step373364 : Forces 13 101 14 [1,3,0,9,11,10,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step296145 : Forces 13 101 13 [1,3,0,9,11,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373363⟩, True.intro⟩, True.intro⟩, step373364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204991 : Forces 13 101 12 [1,3,0,9,11,10,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296145
  decide +kernel

theorem step373365 : Forces 13 101 14 [1,3,0,9,0,10,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step416262 : Forces 13 101 15 [1,3,13,9,0,10,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step416263 : Forces 13 101 15 [1,3,13,9,14,10,11,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step416264 : Forces 13 101 15 [1,3,13,9,0,10,11,7,5,14,6,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step373366 : Forces 13 101 14 [1,3,13,9,0,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373367 : Forces 13 101 14 [1,3,0,9,13,10,11,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step373368 : Forces 13 101 14 [1,3,0,9,0,10,11,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step296146 : Forces 13 101 13 [1,3,0,9,0,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373366⟩, True.intro⟩, step373367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204992 : Forces 13 101 12 [1,3,0,9,0,10,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296146
  decide +kernel

theorem step204993 : Forces 13 101 12 [1,3,0,9,0,10,0,7,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step129931 : Forces 13 101 11 [1,3,0,9,0,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step204989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204990⟩, True.intro⟩, step204991⟩, True.intro⟩, step204992⟩, True.intro⟩, True.intro⟩, step204993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204994 : Forces 13 101 12 [1,3,0,9,0,0,10,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204995 : Forces 13 101 12 [1,3,11,9,0,0,10,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step373369 : Forces 13 101 14 [1,3,0,9,11,0,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step373370 : Forces 13 101 14 [1,3,13,9,11,0,10,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step416265 : Forces 13 101 15 [1,3,0,9,11,13,10,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416266 : Forces 13 101 15 [1,3,14,9,11,13,10,7,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416267 : Forces 13 101 15 [1,3,0,9,11,13,10,7,5,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step373371 : Forces 13 101 14 [1,3,0,9,11,13,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373372 : Forces 13 101 14 [1,3,0,9,11,0,10,7,5,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step296147 : Forces 13 101 13 [1,3,0,9,11,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373370⟩, True.intro⟩, True.intro⟩, step373371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204996 : Forces 13 101 12 [1,3,0,9,11,0,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296147
  decide +kernel

theorem step373373 : Forces 13 101 14 [1,3,0,9,0,11,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373374 : Forces 13 101 14 [1,3,13,9,0,11,10,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step373375 : Forces 13 101 14 [1,3,0,9,13,11,10,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step373376 : Forces 13 101 14 [1,3,0,9,0,11,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step296148 : Forces 13 101 13 [1,3,0,9,0,11,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373374⟩, True.intro⟩, step373375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204997 : Forces 13 101 12 [1,3,0,9,0,11,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296148
  decide +kernel

theorem step204998 : Forces 13 101 12 [1,3,0,9,0,0,10,7,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129932 : Forces 13 101 11 [1,3,0,9,0,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step204994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204995⟩, True.intro⟩, step204996⟩, step204997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129933 : Forces 13 101 11 [1,3,0,9,0,0,0,7,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step71637 : Forces 13 101 10 [1,3,0,9,0,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step129928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129929⟩, True.intro⟩, step129930⟩, step129931⟩, step129932⟩, True.intro⟩, True.intro⟩, step129933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129934 : Forces 13 101 11 [1,3,0,0,9,0,0,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step129935 : Forces 13 101 11 [1,3,10,0,9,0,0,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step204999 : Forces 13 101 12 [1,3,0,10,9,0,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step205000 : Forces 13 101 12 [1,3,11,10,9,0,0,7,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step373377 : Forces 13 101 14 [1,3,0,10,9,11,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416268 : Forces 13 101 15 [1,3,13,10,9,11,0,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416269 : Forces 13 101 15 [1,3,13,10,9,11,14,7,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step416270 : Forces 13 101 15 [1,3,13,10,9,11,0,7,5,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step373378 : Forces 13 101 14 [1,3,13,10,9,11,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416269⟩, True.intro⟩, True.intro⟩, step416270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373379 : Forces 13 101 14 [1,3,0,10,9,11,13,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step373380 : Forces 13 101 14 [1,3,0,10,9,11,0,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step296149 : Forces 13 101 13 [1,3,0,10,9,11,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373379⟩, True.intro⟩, True.intro⟩, step373380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205001 : Forces 13 101 12 [1,3,0,10,9,11,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296149
  decide +kernel

theorem step373381 : Forces 13 101 14 [1,3,0,10,9,0,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step373382 : Forces 13 101 14 [1,3,13,10,9,0,11,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step416271 : Forces 13 101 15 [1,3,0,10,9,13,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416272 : Forces 13 101 15 [1,3,14,10,9,13,11,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416273 : Forces 13 101 15 [1,3,0,10,9,13,11,7,5,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step373383 : Forces 13 101 14 [1,3,0,10,9,13,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373384 : Forces 13 101 14 [1,3,0,10,9,0,11,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step296150 : Forces 13 101 13 [1,3,0,10,9,0,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373382⟩, True.intro⟩, True.intro⟩, step373383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205002 : Forces 13 101 12 [1,3,0,10,9,0,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296150
  decide +kernel

theorem step205003 : Forces 13 101 12 [1,3,0,10,9,0,0,7,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step129936 : Forces 13 101 11 [1,3,0,10,9,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step204999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205000⟩, True.intro⟩, True.intro⟩, step205001⟩, step205002⟩, True.intro⟩, True.intro⟩, step205003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205004 : Forces 13 101 12 [1,3,0,0,9,10,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step373385 : Forces 13 101 14 [1,3,11,0,9,10,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446142 : Forces 13 101 17 [1,3,11,13,9,10,0,7,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446143 : Forces 13 101 17 [1,3,11,13,9,10,16,7,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step446144 : Forces 13 101 17 [1,3,11,13,9,10,0,7,5,16,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step437262 : Forces 13 101 16 [1,3,11,13,9,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step446142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446143⟩, True.intro⟩, True.intro⟩, step446144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416274 : Forces 13 101 15 [1,3,11,13,9,10,0,7,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437262
  decide +kernel

theorem step373386 : Forces 13 101 14 [1,3,11,13,9,10,0,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step416274
  decide +kernel

theorem step446145 : Forces 13 101 17 [1,3,11,0,9,10,13,7,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446146 : Forces 13 101 17 [1,3,11,16,9,10,13,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step449709 : Forces 13 101 18 [1,3,11,0,9,10,13,7,5,16,6,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449710 : Forces 13 101 18 [1,3,11,17,9,10,13,7,5,16,6,2] [] Required := by
  refine collision 3 6 7 12 36 ?_
  decide +kernel

theorem step446147 : Forces 13 101 17 [1,3,11,0,9,10,13,7,5,16,6,2] [] Required := by
  refine splitGap ?_ step449709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437263 : Forces 13 101 16 [1,3,11,0,9,10,13,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step446145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416275 : Forces 13 101 15 [1,3,11,0,9,10,13,7,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437263
  decide +kernel

theorem step373387 : Forces 13 101 14 [1,3,11,0,9,10,13,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step416275
  decide +kernel

theorem step373388 : Forces 13 101 14 [1,3,11,0,9,10,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step296151 : Forces 13 101 13 [1,3,11,0,9,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373386⟩, True.intro⟩, True.intro⟩, step373387⟩, True.intro⟩, True.intro⟩, step373388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205005 : Forces 13 101 12 [1,3,11,0,9,10,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296151
  decide +kernel

theorem step373389 : Forces 13 101 14 [1,3,0,11,9,10,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416276 : Forces 13 101 15 [1,3,13,11,9,10,0,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416277 : Forces 13 101 15 [1,3,13,11,9,10,14,7,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step416278 : Forces 13 101 15 [1,3,13,11,9,10,0,7,5,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step373390 : Forces 13 101 14 [1,3,13,11,9,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416277⟩, True.intro⟩, True.intro⟩, step416278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373391 : Forces 13 101 14 [1,3,0,11,9,10,13,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step373392 : Forces 13 101 14 [1,3,0,11,9,10,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step296152 : Forces 13 101 13 [1,3,0,11,9,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373391⟩, True.intro⟩, True.intro⟩, step373392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205006 : Forces 13 101 12 [1,3,0,11,9,10,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296152
  decide +kernel

theorem step373393 : Forces 13 101 14 [1,3,0,0,9,10,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step416279 : Forces 13 101 15 [1,3,13,0,9,10,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step416280 : Forces 13 101 15 [1,3,13,14,9,10,11,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step416281 : Forces 13 101 15 [1,3,13,0,9,10,11,7,5,14,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step373394 : Forces 13 101 14 [1,3,13,0,9,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416282 : Forces 13 101 15 [1,3,0,13,9,10,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416283 : Forces 13 101 15 [1,3,14,13,9,10,11,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416284 : Forces 13 101 15 [1,3,0,13,9,10,11,7,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step373395 : Forces 13 101 14 [1,3,0,13,9,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373396 : Forces 13 101 14 [1,3,0,0,9,10,11,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step296153 : Forces 13 101 13 [1,3,0,0,9,10,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373394⟩, step373395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205007 : Forces 13 101 12 [1,3,0,0,9,10,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296153
  decide +kernel

theorem step205008 : Forces 13 101 12 [1,3,0,0,9,10,0,7,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step129937 : Forces 13 101 11 [1,3,0,0,9,10,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205005⟩, step205006⟩, True.intro⟩, True.intro⟩, step205007⟩, True.intro⟩, True.intro⟩, step205008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205009 : Forces 13 101 12 [1,3,0,0,9,0,10,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step205010 : Forces 13 101 12 [1,3,11,0,9,0,10,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step373397 : Forces 13 101 14 [1,3,0,11,9,0,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step373398 : Forces 13 101 14 [1,3,13,11,9,0,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step373399 : Forces 13 101 14 [1,3,0,11,9,13,10,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step373400 : Forces 13 101 14 [1,3,0,11,9,0,10,7,5,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step296154 : Forces 13 101 13 [1,3,0,11,9,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373398⟩, True.intro⟩, True.intro⟩, step373399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205011 : Forces 13 101 12 [1,3,0,11,9,0,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296154
  decide +kernel

theorem step373401 : Forces 13 101 14 [1,3,0,0,9,11,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373402 : Forces 13 101 14 [1,3,13,0,9,11,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step373403 : Forces 13 101 14 [1,3,0,13,9,11,10,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step373404 : Forces 13 101 14 [1,3,0,0,9,11,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step296155 : Forces 13 101 13 [1,3,0,0,9,11,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373402⟩, step373403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205012 : Forces 13 101 12 [1,3,0,0,9,11,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296155
  decide +kernel

theorem step205013 : Forces 13 101 12 [1,3,0,0,9,0,10,7,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129938 : Forces 13 101 11 [1,3,0,0,9,0,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205010⟩, step205011⟩, True.intro⟩, step205012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129939 : Forces 13 101 11 [1,3,0,0,9,0,0,7,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step71638 : Forces 13 101 10 [1,3,0,0,9,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step129934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129935⟩, step129936⟩, True.intro⟩, step129937⟩, step129938⟩, True.intro⟩, True.intro⟩, step129939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129940 : Forces 13 101 11 [1,3,0,0,0,9,0,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step129941 : Forces 13 101 11 [1,3,10,0,0,9,0,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step205014 : Forces 13 101 12 [1,3,0,10,0,9,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step373405 : Forces 13 101 14 [1,3,11,10,0,9,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446148 : Forces 13 101 17 [1,3,11,10,13,9,0,7,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446149 : Forces 13 101 17 [1,3,11,10,13,9,16,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step446150 : Forces 13 101 17 [1,3,11,10,13,9,0,7,5,16,6,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step437264 : Forces 13 101 16 [1,3,11,10,13,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step446148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446149⟩, True.intro⟩, True.intro⟩, step446150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416285 : Forces 13 101 15 [1,3,11,10,13,9,0,7,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437264
  decide +kernel

theorem step373406 : Forces 13 101 14 [1,3,11,10,13,9,0,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step416285
  decide +kernel

theorem step373407 : Forces 13 101 14 [1,3,11,10,0,9,13,7,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step373408 : Forces 13 101 14 [1,3,11,10,0,9,0,7,5,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step296156 : Forces 13 101 13 [1,3,11,10,0,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373406⟩, True.intro⟩, step373407⟩, True.intro⟩, True.intro⟩, step373408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205015 : Forces 13 101 12 [1,3,11,10,0,9,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296156
  decide +kernel

theorem step373409 : Forces 13 101 14 [1,3,0,10,11,9,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416286 : Forces 13 101 15 [1,3,13,10,11,9,0,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416287 : Forces 13 101 15 [1,3,13,10,11,9,14,7,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step416288 : Forces 13 101 15 [1,3,13,10,11,9,0,7,5,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step373410 : Forces 13 101 14 [1,3,13,10,11,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416287⟩, True.intro⟩, True.intro⟩, step416288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373411 : Forces 13 101 14 [1,3,0,10,11,9,13,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step373412 : Forces 13 101 14 [1,3,0,10,11,9,0,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296157 : Forces 13 101 13 [1,3,0,10,11,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373411⟩, True.intro⟩, True.intro⟩, step373412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205016 : Forces 13 101 12 [1,3,0,10,11,9,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296157
  decide +kernel

theorem step373413 : Forces 13 101 14 [1,3,0,10,0,9,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373414 : Forces 13 101 14 [1,3,13,10,0,9,11,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step373415 : Forces 13 101 14 [1,3,0,10,13,9,11,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step373416 : Forces 13 101 14 [1,3,0,10,0,9,11,7,5,13,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296158 : Forces 13 101 13 [1,3,0,10,0,9,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373414⟩, True.intro⟩, step373415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205017 : Forces 13 101 12 [1,3,0,10,0,9,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296158
  decide +kernel

theorem step205018 : Forces 13 101 12 [1,3,0,10,0,9,0,7,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step129942 : Forces 13 101 11 [1,3,0,10,0,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205015⟩, True.intro⟩, step205016⟩, True.intro⟩, step205017⟩, True.intro⟩, True.intro⟩, step205018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205019 : Forces 13 101 12 [1,3,0,0,10,9,0,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step373417 : Forces 13 101 14 [1,3,11,0,10,9,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446151 : Forces 13 101 17 [1,3,11,13,10,9,0,7,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446152 : Forces 13 101 17 [1,3,11,13,10,9,16,7,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step446153 : Forces 13 101 17 [1,3,11,13,10,9,0,7,5,16,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step437265 : Forces 13 101 16 [1,3,11,13,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step446151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446152⟩, True.intro⟩, True.intro⟩, step446153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416289 : Forces 13 101 15 [1,3,11,13,10,9,0,7,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437265
  decide +kernel

theorem step373418 : Forces 13 101 14 [1,3,11,13,10,9,0,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step416289
  decide +kernel

theorem step446154 : Forces 13 101 17 [1,3,11,0,10,9,13,7,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449711 : Forces 13 101 18 [1,3,11,16,10,9,13,7,5,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449712 : Forces 13 101 18 [1,3,11,16,10,9,13,7,5,17,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step446155 : Forces 13 101 17 [1,3,11,16,10,9,13,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step449711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446156 : Forces 13 101 17 [1,3,11,0,10,9,13,7,5,16,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step437266 : Forces 13 101 16 [1,3,11,0,10,9,13,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step446154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416290 : Forces 13 101 15 [1,3,11,0,10,9,13,7,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step437266
  decide +kernel

theorem step373419 : Forces 13 101 14 [1,3,11,0,10,9,13,7,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step416290
  decide +kernel

theorem step373420 : Forces 13 101 14 [1,3,11,0,10,9,0,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step296159 : Forces 13 101 13 [1,3,11,0,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373418⟩, True.intro⟩, True.intro⟩, step373419⟩, True.intro⟩, True.intro⟩, step373420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205020 : Forces 13 101 12 [1,3,11,0,10,9,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296159
  decide +kernel

theorem step373421 : Forces 13 101 14 [1,3,0,11,10,9,0,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416291 : Forces 13 101 15 [1,3,13,11,10,9,0,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416292 : Forces 13 101 15 [1,3,13,11,10,9,14,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step416293 : Forces 13 101 15 [1,3,13,11,10,9,0,7,5,14,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step373422 : Forces 13 101 14 [1,3,13,11,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416292⟩, True.intro⟩, True.intro⟩, step416293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416294 : Forces 13 101 15 [1,3,0,11,10,9,13,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416295 : Forces 13 101 15 [1,3,14,11,10,9,13,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step416296 : Forces 13 101 15 [1,3,0,11,10,9,13,7,5,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step373423 : Forces 13 101 14 [1,3,0,11,10,9,13,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373424 : Forces 13 101 14 [1,3,0,11,10,9,0,7,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296160 : Forces 13 101 13 [1,3,0,11,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373423⟩, True.intro⟩, True.intro⟩, step373424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205021 : Forces 13 101 12 [1,3,0,11,10,9,0,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296160
  decide +kernel

theorem step373425 : Forces 13 101 14 [1,3,0,0,10,9,11,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step416297 : Forces 13 101 15 [1,3,13,0,10,9,11,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step416298 : Forces 13 101 15 [1,3,13,14,10,9,11,7,5,0,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step416299 : Forces 13 101 15 [1,3,13,0,10,9,11,7,5,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step373426 : Forces 13 101 14 [1,3,13,0,10,9,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373427 : Forces 13 101 14 [1,3,0,13,10,9,11,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step373428 : Forces 13 101 14 [1,3,0,0,10,9,11,7,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step296161 : Forces 13 101 13 [1,3,0,0,10,9,11,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373426⟩, step373427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205022 : Forces 13 101 12 [1,3,0,0,10,9,11,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296161
  decide +kernel

theorem step205023 : Forces 13 101 12 [1,3,0,0,10,9,0,7,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step129943 : Forces 13 101 11 [1,3,0,0,10,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205020⟩, step205021⟩, True.intro⟩, True.intro⟩, step205022⟩, True.intro⟩, True.intro⟩, step205023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205024 : Forces 13 101 12 [1,3,0,0,0,9,10,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step205025 : Forces 13 101 12 [1,3,11,0,0,9,10,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step373429 : Forces 13 101 14 [1,3,0,11,0,9,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373430 : Forces 13 101 14 [1,3,13,11,0,9,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step373431 : Forces 13 101 14 [1,3,0,11,13,9,10,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step373432 : Forces 13 101 14 [1,3,0,11,0,9,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step296162 : Forces 13 101 13 [1,3,0,11,0,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373430⟩, True.intro⟩, step373431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205026 : Forces 13 101 12 [1,3,0,11,0,9,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296162
  decide +kernel

theorem step373433 : Forces 13 101 14 [1,3,0,0,11,9,10,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373434 : Forces 13 101 14 [1,3,13,0,11,9,10,7,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step416300 : Forces 13 101 15 [1,3,0,13,11,9,10,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416301 : Forces 13 101 15 [1,3,14,13,11,9,10,7,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416302 : Forces 13 101 15 [1,3,0,13,11,9,10,7,5,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step373435 : Forces 13 101 14 [1,3,0,13,11,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373436 : Forces 13 101 14 [1,3,0,0,11,9,10,7,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step296163 : Forces 13 101 13 [1,3,0,0,11,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373434⟩, step373435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205027 : Forces 13 101 12 [1,3,0,0,11,9,10,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296163
  decide +kernel

theorem step205028 : Forces 13 101 12 [1,3,0,0,0,9,10,7,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step129944 : Forces 13 101 11 [1,3,0,0,0,9,10,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205025⟩, step205026⟩, step205027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129945 : Forces 13 101 11 [1,3,0,0,0,9,0,7,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step71639 : Forces 13 101 10 [1,3,0,0,0,9,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step129940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129941⟩, step129942⟩, step129943⟩, True.intro⟩, step129944⟩, True.intro⟩, True.intro⟩, step129945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129946 : Forces 13 101 11 [1,3,0,0,0,0,9,7,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step129947 : Forces 13 101 11 [1,3,10,0,0,0,9,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step205029 : Forces 13 101 12 [1,3,0,10,0,0,9,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step205030 : Forces 13 101 12 [1,3,11,10,0,0,9,7,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step205031 : Forces 13 101 12 [1,3,0,10,11,0,9,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step373437 : Forces 13 101 14 [1,3,0,10,0,11,9,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373438 : Forces 13 101 14 [1,3,13,10,0,11,9,7,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step416303 : Forces 13 101 15 [1,3,0,10,13,11,9,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416304 : Forces 13 101 15 [1,3,14,10,13,11,9,7,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step416305 : Forces 13 101 15 [1,3,0,10,13,11,9,7,5,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step373439 : Forces 13 101 14 [1,3,0,10,13,11,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373440 : Forces 13 101 14 [1,3,0,10,0,11,9,7,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step296164 : Forces 13 101 13 [1,3,0,10,0,11,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373438⟩, True.intro⟩, step373439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205032 : Forces 13 101 12 [1,3,0,10,0,11,9,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296164
  decide +kernel

theorem step205033 : Forces 13 101 12 [1,3,0,10,0,0,9,7,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step129948 : Forces 13 101 11 [1,3,0,10,0,0,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205030⟩, True.intro⟩, step205031⟩, step205032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205034 : Forces 13 101 12 [1,3,0,0,10,0,9,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step205035 : Forces 13 101 12 [1,3,11,0,10,0,9,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step205036 : Forces 13 101 12 [1,3,0,11,10,0,9,7,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step205037 : Forces 13 101 12 [1,3,0,0,10,11,9,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step205038 : Forces 13 101 12 [1,3,0,0,10,0,9,7,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step129949 : Forces 13 101 11 [1,3,0,0,10,0,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205035⟩, step205036⟩, True.intro⟩, step205037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205039 : Forces 13 101 12 [1,3,0,0,0,10,9,7,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step205040 : Forces 13 101 12 [1,3,11,0,0,10,9,7,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step373441 : Forces 13 101 14 [1,3,0,11,0,10,9,7,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373442 : Forces 13 101 14 [1,3,13,11,0,10,9,7,5,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step416306 : Forces 13 101 15 [1,3,0,11,13,10,9,7,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437267 : Forces 13 101 16 [1,3,14,11,13,10,9,7,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step437268 : Forces 13 101 16 [1,3,14,11,13,10,9,7,5,15,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step416307 : Forces 13 101 15 [1,3,14,11,13,10,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step437267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416308 : Forces 13 101 15 [1,3,0,11,13,10,9,7,5,14,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step373443 : Forces 13 101 14 [1,3,0,11,13,10,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step416306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373444 : Forces 13 101 14 [1,3,0,11,0,10,9,7,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step296165 : Forces 13 101 13 [1,3,0,11,0,10,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step373441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373442⟩, True.intro⟩, step373443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205041 : Forces 13 101 12 [1,3,0,11,0,10,9,7,5,0,6,2] [] Required := by
  refine advance 7 9 ?_ step296165
  decide +kernel

theorem step205042 : Forces 13 101 12 [1,3,0,0,11,10,9,7,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step205043 : Forces 13 101 12 [1,3,0,0,0,10,9,7,5,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step129950 : Forces 13 101 11 [1,3,0,0,0,10,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step205039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205040⟩, step205041⟩, step205042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129951 : Forces 13 101 11 [1,3,0,0,0,0,9,7,5,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step71640 : Forces 13 101 10 [1,3,0,0,0,0,9,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step129946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129947⟩, step129948⟩, step129949⟩, step129950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71641 : Forces 13 101 10 [1,3,0,0,0,0,0,7,5,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step33339 : Forces 13 101 9 [1,3,0,0,0,0,0,7,5,0,6,2] [] Required := by
  refine splitGap ?_ step71635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71636⟩, step71637⟩, step71638⟩, step71639⟩, step71640⟩, True.intro⟩, True.intro⟩, step71641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14697 : Forces 13 101 8 [1,3,0,0,0,0,0,7,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33339
  decide +kernel

theorem step14698 : Forces 13 101 8 [1,3,0,0,0,0,0,0,5,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step6831 : Forces 13 101 7 [1,3,0,0,0,0,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f2c518828c2),(1,p 0x3262d46534d13cd24418820c2),(1,p 0x3262d44d344f34b1c318818c2)] ?_
  decide +kernel

theorem step14699 : Forces 13 101 8 [1,3,6,0,0,0,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a278a41852082902),(1,p 0x19316a329a689e68841842082102),(1,p 0x19316a269a279a2908)] ?_
  decide +kernel

theorem step14700 : Forces 13 101 8 [1,3,6,7,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

end Pure13L101
