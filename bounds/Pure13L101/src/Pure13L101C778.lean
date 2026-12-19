import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31674 : Forces 13 101 9 [1,3,0,5,6,0,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31675 : Forces 13 101 9 [1,3,8,5,6,0,0,7,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31676 : Forces 13 101 9 [1,3,0,5,6,8,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step31677 : Forces 13 101 9 [1,3,0,5,6,0,8,7,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x65964c4a0524e44831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step31678 : Forces 13 101 9 [1,3,0,5,6,0,0,7,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67068 : Forces 13 101 10 [1,3,0,5,6,0,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67069 : Forces 13 101 10 [1,3,9,5,6,0,0,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step67070 : Forces 13 101 10 [1,3,0,5,6,9,0,7,0,8,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step67071 : Forces 13 101 10 [1,3,0,5,6,0,9,7,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step67072 : Forces 13 101 10 [1,3,0,5,6,0,0,7,9,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67073 : Forces 13 101 10 [1,3,0,5,6,0,0,7,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31679 : Forces 13 101 9 [1,3,0,5,6,0,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step67068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67069⟩, True.intro⟩, True.intro⟩, step67070⟩, step67071⟩, True.intro⟩, step67072⟩, True.intro⟩, step67073⟩, True.intro⟩
  decide +kernel

theorem step67074 : Forces 13 101 10 [1,3,0,5,6,0,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67075 : Forces 13 101 10 [1,3,9,5,6,0,0,7,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step67076 : Forces 13 101 10 [1,3,0,5,6,9,0,7,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step285530 : Forces 13 101 13 [1,3,0,5,6,0,9,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step285531 : Forces 13 101 13 [1,3,12,5,6,0,9,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step285532 : Forces 13 101 13 [1,3,0,5,6,12,9,7,0,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step366641 : Forces 13 101 14 [1,3,0,5,6,0,9,7,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366642 : Forces 13 101 14 [1,3,13,5,6,0,9,7,12,0,8,2] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step366643 : Forces 13 101 14 [1,3,0,5,6,13,9,7,12,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step412942 : Forces 13 101 15 [1,3,0,5,6,0,9,7,12,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step412943 : Forces 13 101 15 [1,3,14,5,6,0,9,7,12,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step412944 : Forces 13 101 15 [1,3,0,5,6,14,9,7,12,13,8,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step366644 : Forces 13 101 14 [1,3,0,5,6,0,9,7,12,13,8,2] [] Required := by
  refine splitGap ?_ step412942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412943⟩, True.intro⟩, True.intro⟩, step412944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285533 : Forces 13 101 13 [1,3,0,5,6,0,9,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step366641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366642⟩, True.intro⟩, True.intro⟩, step366643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366645 : Forces 13 101 14 [1,3,0,5,6,0,9,7,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366646 : Forces 13 101 14 [1,3,13,5,6,0,9,7,0,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step366647 : Forces 13 101 14 [1,3,0,5,6,13,9,7,0,12,8,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step366648 : Forces 13 101 14 [1,3,0,5,6,0,9,7,13,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step285534 : Forces 13 101 13 [1,3,0,5,6,0,9,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step366645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366646⟩, True.intro⟩, True.intro⟩, step366647⟩, True.intro⟩, True.intro⟩, step366648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196361 : Forces 13 101 12 [1,3,0,5,6,0,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step285530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285531⟩, True.intro⟩, True.intro⟩, step285532⟩, True.intro⟩, True.intro⟩, step285533⟩, step285534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122745 : Forces 13 101 11 [1,3,0,5,6,0,9,7,0,0,8,2] [] Required := by
  refine advance 3 5 ?_ step196361
  decide +kernel

theorem step67077 : Forces 13 101 10 [1,3,0,5,6,0,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122745
  decide +kernel

theorem step285535 : Forces 13 101 13 [1,3,0,5,6,0,0,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step285536 : Forces 13 101 13 [1,3,12,5,6,0,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step285537 : Forces 13 101 13 [1,3,0,5,6,12,0,7,9,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730839441c834618830c2),(454,p 0xc98a48c520a92730839441c834518828c2)] ?_
  decide +kernel

theorem step366649 : Forces 13 101 14 [1,3,0,5,6,0,12,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366650 : Forces 13 101 14 [1,3,13,5,6,0,12,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step366651 : Forces 13 101 14 [1,3,0,5,6,13,12,7,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step366652 : Forces 13 101 14 [1,3,0,5,6,0,12,7,9,13,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step285538 : Forces 13 101 13 [1,3,0,5,6,0,12,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step366649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366650⟩, True.intro⟩, True.intro⟩, step366651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366653 : Forces 13 101 14 [1,3,0,5,6,0,0,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step366654 : Forces 13 101 14 [1,3,13,5,6,0,0,7,9,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step412945 : Forces 13 101 15 [1,3,0,5,6,13,0,7,9,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step412946 : Forces 13 101 15 [1,3,14,5,6,13,0,7,9,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step412947 : Forces 13 101 15 [1,3,0,5,6,13,14,7,9,12,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step366655 : Forces 13 101 14 [1,3,0,5,6,13,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step412945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366656 : Forces 13 101 14 [1,3,0,5,6,0,13,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step285539 : Forces 13 101 13 [1,3,0,5,6,0,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step366653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366654⟩, True.intro⟩, True.intro⟩, step366655⟩, step366656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196362 : Forces 13 101 12 [1,3,0,5,6,0,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step285535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285536⟩, True.intro⟩, True.intro⟩, step285537⟩, step285538⟩, True.intro⟩, True.intro⟩, step285539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122746 : Forces 13 101 11 [1,3,0,5,6,0,0,7,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step196362
  decide +kernel

theorem step67078 : Forces 13 101 10 [1,3,0,5,6,0,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122746
  decide +kernel

theorem step285540 : Forces 13 101 13 [1,3,0,5,6,0,0,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step285541 : Forces 13 101 13 [1,3,12,5,6,0,0,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step366657 : Forces 13 101 14 [1,3,0,5,6,12,0,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step366658 : Forces 13 101 14 [1,3,13,5,6,12,0,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step412948 : Forces 13 101 15 [1,3,0,5,6,12,13,7,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412949 : Forces 13 101 15 [1,3,14,5,6,12,13,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step412950 : Forces 13 101 15 [1,3,0,5,6,12,13,7,14,9,8,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step366659 : Forces 13 101 14 [1,3,0,5,6,12,13,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step412948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412951 : Forces 13 101 15 [1,3,0,5,6,12,0,7,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step412952 : Forces 13 101 15 [1,3,14,5,6,12,0,7,13,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step412953 : Forces 13 101 15 [1,3,0,5,6,12,14,7,13,9,8,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step366660 : Forces 13 101 14 [1,3,0,5,6,12,0,7,13,9,8,2] [] Required := by
  refine splitGap ?_ step412951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285542 : Forces 13 101 13 [1,3,0,5,6,12,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step366657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366659⟩, True.intro⟩, step366660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285543 : Forces 13 101 13 [1,3,0,5,6,0,12,7,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step285544 : Forces 13 101 13 [1,3,0,5,6,0,0,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step196363 : Forces 13 101 12 [1,3,0,5,6,0,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step285540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285541⟩, True.intro⟩, True.intro⟩, step285542⟩, step285543⟩, True.intro⟩, step285544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122747 : Forces 13 101 11 [1,3,0,5,6,0,0,7,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step196363
  decide +kernel

theorem step67079 : Forces 13 101 10 [1,3,0,5,6,0,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step122747
  decide +kernel

theorem step31680 : Forces 13 101 9 [1,3,0,5,6,0,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step67074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67075⟩, True.intro⟩, True.intro⟩, step67076⟩, step67077⟩, True.intro⟩, step67078⟩, step67079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14335 : Forces 13 101 8 [1,3,0,5,6,0,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step31674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31675⟩, True.intro⟩, True.intro⟩, step31676⟩, step31677⟩, True.intro⟩, step31678⟩, step31679⟩, step31680⟩, True.intro⟩
  decide +kernel

theorem step31681 : Forces 13 101 9 [1,3,0,5,6,0,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31682 : Forces 13 101 9 [1,3,8,5,6,0,0,0,7,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31683 : Forces 13 101 9 [1,3,0,5,6,8,0,0,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step67080 : Forces 13 101 10 [1,3,0,5,6,0,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67081 : Forces 13 101 10 [1,3,9,5,6,0,8,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step67082 : Forces 13 101 10 [1,3,0,5,6,9,8,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step67083 : Forces 13 101 10 [1,3,0,5,6,0,8,9,7,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step67084 : Forces 13 101 10 [1,3,0,5,6,0,8,0,7,9,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d4316932520e4c831439882c518828c2),(555,p 0x3262d431692a520e44731439882c518828c2),(1111,p 0xc5ac318c)] ?_
  decide +kernel

theorem step67085 : Forces 13 101 10 [1,3,0,5,6,0,8,0,7,0,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31684 : Forces 13 101 9 [1,3,0,5,6,0,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step67080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67081⟩, True.intro⟩, True.intro⟩, step67082⟩, True.intro⟩, step67083⟩, True.intro⟩, step67084⟩, step67085⟩, True.intro⟩
  decide +kernel

theorem step31685 : Forces 13 101 9 [1,3,0,5,6,0,0,8,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67086 : Forces 13 101 10 [1,3,0,5,6,0,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67087 : Forces 13 101 10 [1,3,9,5,6,0,0,0,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step67088 : Forces 13 101 10 [1,3,0,5,6,9,0,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step67089 : Forces 13 101 10 [1,3,0,5,6,0,9,0,7,8,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d4316932520e4c831439882c518828c2),(555,p 0x3262d431692a520e44731439882c518828c2),(1111,p 0xc5ac318c)] ?_
  decide +kernel

theorem step67090 : Forces 13 101 10 [1,3,0,5,6,0,0,9,7,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67091 : Forces 13 101 10 [1,3,0,5,6,0,0,0,7,8,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31686 : Forces 13 101 9 [1,3,0,5,6,0,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step67086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67087⟩, True.intro⟩, True.intro⟩, step67088⟩, step67089⟩, step67090⟩, True.intro⟩, True.intro⟩, step67091⟩, True.intro⟩
  decide +kernel

theorem step67092 : Forces 13 101 10 [1,3,0,5,6,0,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step67093 : Forces 13 101 10 [1,3,9,5,6,0,0,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step285545 : Forces 13 101 13 [1,3,0,5,6,9,0,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step285546 : Forces 13 101 13 [1,3,12,5,6,9,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step285547 : Forces 13 101 13 [1,3,0,5,6,9,12,0,7,0,8,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a4992907128309414420834618830c2),(770,p 0x32629254941c420c2c518828c2),(2051,p 0xa5284210)] ?_
  decide +kernel

theorem step285548 : Forces 13 101 13 [1,3,0,5,6,9,0,12,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step285549 : Forces 13 101 13 [1,3,0,5,6,9,0,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step196364 : Forces 13 101 12 [1,3,0,5,6,9,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step285545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285547⟩, step285548⟩, True.intro⟩, step285549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122748 : Forces 13 101 11 [1,3,0,5,6,9,0,0,7,0,8,2] [] Required := by
  refine advance 3 5 ?_ step196364
  decide +kernel

theorem step67094 : Forces 13 101 10 [1,3,0,5,6,9,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122748
  decide +kernel

theorem step285550 : Forces 13 101 13 [1,3,0,5,6,0,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285551 : Forces 13 101 13 [1,3,12,5,6,0,9,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366661 : Forces 13 101 14 [1,3,0,5,6,12,9,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step366662 : Forces 13 101 14 [1,3,13,5,6,12,9,0,7,0,8,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step412954 : Forces 13 101 15 [1,3,0,5,6,12,9,13,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412955 : Forces 13 101 15 [1,3,14,5,6,12,9,13,7,0,8,2] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step412956 : Forces 13 101 15 [1,3,0,5,6,12,9,13,7,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step366663 : Forces 13 101 14 [1,3,0,5,6,12,9,13,7,0,8,2] [] Required := by
  refine splitGap ?_ step412954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366664 : Forces 13 101 14 [1,3,0,5,6,12,9,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step285552 : Forces 13 101 13 [1,3,0,5,6,12,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step366661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366663⟩, True.intro⟩, step366664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366665 : Forces 13 101 14 [1,3,0,5,6,0,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366666 : Forces 13 101 14 [1,3,13,5,6,0,9,12,7,0,8,2] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step366667 : Forces 13 101 14 [1,3,0,5,6,13,9,12,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step366668 : Forces 13 101 14 [1,3,0,5,6,0,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step285553 : Forces 13 101 13 [1,3,0,5,6,0,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step366665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366666⟩, True.intro⟩, True.intro⟩, step366667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366669 : Forces 13 101 14 [1,3,0,5,6,0,9,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step366670 : Forces 13 101 14 [1,3,13,5,6,0,9,0,7,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step366671 : Forces 13 101 14 [1,3,0,5,6,13,9,0,7,12,8,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step366672 : Forces 13 101 14 [1,3,0,5,6,0,9,13,7,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step285554 : Forces 13 101 13 [1,3,0,5,6,0,9,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step366669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366670⟩, True.intro⟩, True.intro⟩, step366671⟩, True.intro⟩, step366672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196365 : Forces 13 101 12 [1,3,0,5,6,0,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step285550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285551⟩, True.intro⟩, True.intro⟩, step285552⟩, True.intro⟩, step285553⟩, True.intro⟩, step285554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122749 : Forces 13 101 11 [1,3,0,5,6,0,9,0,7,0,8,2] [] Required := by
  refine advance 3 5 ?_ step196365
  decide +kernel

theorem step67095 : Forces 13 101 10 [1,3,0,5,6,0,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122749
  decide +kernel

theorem step285555 : Forces 13 101 13 [1,3,0,5,6,0,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step285556 : Forces 13 101 13 [1,3,12,5,6,0,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step366673 : Forces 13 101 14 [1,3,0,5,6,12,0,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366674 : Forces 13 101 14 [1,3,13,5,6,12,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step366675 : Forces 13 101 14 [1,3,0,5,6,12,13,9,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step366676 : Forces 13 101 14 [1,3,0,5,6,12,0,9,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step285557 : Forces 13 101 13 [1,3,0,5,6,12,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step366673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366675⟩, True.intro⟩, True.intro⟩, step366676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366677 : Forces 13 101 14 [1,3,0,5,6,0,12,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366678 : Forces 13 101 14 [1,3,13,5,6,0,12,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step412957 : Forces 13 101 15 [1,3,0,5,6,13,12,9,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412958 : Forces 13 101 15 [1,3,14,5,6,13,12,9,7,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step412959 : Forces 13 101 15 [1,3,0,5,6,13,12,9,7,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step366679 : Forces 13 101 14 [1,3,0,5,6,13,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step412957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366680 : Forces 13 101 14 [1,3,0,5,6,0,12,9,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step285558 : Forces 13 101 13 [1,3,0,5,6,0,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step366677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366678⟩, True.intro⟩, True.intro⟩, step366679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285559 : Forces 13 101 13 [1,3,0,5,6,0,0,9,7,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step196366 : Forces 13 101 12 [1,3,0,5,6,0,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step285555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285556⟩, True.intro⟩, True.intro⟩, step285557⟩, step285558⟩, True.intro⟩, True.intro⟩, step285559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122750 : Forces 13 101 11 [1,3,0,5,6,0,0,9,7,0,8,2] [] Required := by
  refine advance 3 5 ?_ step196366
  decide +kernel

theorem step67096 : Forces 13 101 10 [1,3,0,5,6,0,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122750
  decide +kernel

theorem step67097 : Forces 13 101 10 [1,3,0,5,6,0,0,0,7,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31687 : Forces 13 101 9 [1,3,0,5,6,0,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step67092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67093⟩, True.intro⟩, True.intro⟩, step67094⟩, step67095⟩, step67096⟩, True.intro⟩, step67097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14336 : Forces 13 101 8 [1,3,0,5,6,0,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step31681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31682⟩, True.intro⟩, True.intro⟩, step31683⟩, step31684⟩, step31685⟩, True.intro⟩, step31686⟩, step31687⟩, True.intro⟩
  decide +kernel

end Pure13L101
