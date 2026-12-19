import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step135862 : Forces 13 101 11 [1,4,0,9,3,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step135863 : Forces 13 101 11 [1,4,10,9,3,0,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step212616 : Forces 13 101 12 [1,4,0,9,3,10,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step212617 : Forces 13 101 12 [1,4,11,9,3,10,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step212618 : Forces 13 101 12 [1,4,0,9,3,10,11,7,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step212619 : Forces 13 101 12 [1,4,0,9,3,10,0,7,11,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step418989 : Forces 13 101 15 [1,4,0,9,3,10,0,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step418990 : Forces 13 101 15 [1,4,14,9,3,10,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step438762 : Forces 13 101 16 [1,4,0,9,3,10,14,7,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438763 : Forces 13 101 16 [1,4,15,9,3,10,14,7,0,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step438764 : Forces 13 101 16 [1,4,0,9,3,10,14,7,15,11,6,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step418991 : Forces 13 101 15 [1,4,0,9,3,10,14,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step438762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438765 : Forces 13 101 16 [1,4,0,9,3,10,0,7,14,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438766 : Forces 13 101 16 [1,4,15,9,3,10,0,7,14,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step438767 : Forces 13 101 16 [1,4,0,9,3,10,15,7,14,11,6,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step418992 : Forces 13 101 15 [1,4,0,9,3,10,0,7,14,11,6,2] [] Required := by
  refine splitGap ?_ step438765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378333 : Forces 13 101 14 [1,4,0,9,3,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step418989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418991⟩, True.intro⟩, step418992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305355 : Forces 13 101 13 [1,4,0,9,3,10,0,7,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step378333
  decide +kernel

theorem step212620 : Forces 13 101 12 [1,4,0,9,3,10,0,7,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step305355
  decide +kernel

theorem step135864 : Forces 13 101 11 [1,4,0,9,3,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212618⟩, True.intro⟩, step212619⟩, step212620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212621 : Forces 13 101 12 [1,4,0,9,3,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step212622 : Forces 13 101 12 [1,4,11,9,3,0,10,7,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step378334 : Forces 13 101 14 [1,4,0,9,3,11,10,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step378335 : Forces 13 101 14 [1,4,13,9,3,11,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step378336 : Forces 13 101 14 [1,4,0,9,3,11,10,7,13,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step378337 : Forces 13 101 14 [1,4,0,9,3,11,10,7,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step305356 : Forces 13 101 13 [1,4,0,9,3,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step378334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378336⟩, step378337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212623 : Forces 13 101 12 [1,4,0,9,3,11,10,7,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305356
  decide +kernel

theorem step378338 : Forces 13 101 14 [1,4,0,9,3,0,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378339 : Forces 13 101 14 [1,4,13,9,3,0,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step418993 : Forces 13 101 15 [1,4,0,9,3,13,10,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418994 : Forces 13 101 15 [1,4,14,9,3,13,10,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418995 : Forces 13 101 15 [1,4,0,9,3,13,10,7,11,14,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step378340 : Forces 13 101 14 [1,4,0,9,3,13,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step418993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418996 : Forces 13 101 15 [1,4,0,9,3,0,10,7,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418997 : Forces 13 101 15 [1,4,14,9,3,0,10,7,11,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step418998 : Forces 13 101 15 [1,4,0,9,3,14,10,7,11,13,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step378341 : Forces 13 101 14 [1,4,0,9,3,0,10,7,11,13,6,2] [] Required := by
  refine splitGap ?_ step418996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418997⟩, True.intro⟩, True.intro⟩, step418998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305357 : Forces 13 101 13 [1,4,0,9,3,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step378338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378339⟩, True.intro⟩, True.intro⟩, step378340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212624 : Forces 13 101 12 [1,4,0,9,3,0,10,7,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305357
  decide +kernel

theorem step212625 : Forces 13 101 12 [1,4,0,9,3,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step135865 : Forces 13 101 11 [1,4,0,9,3,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212622⟩, True.intro⟩, True.intro⟩, step212623⟩, True.intro⟩, True.intro⟩, step212624⟩, step212625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212626 : Forces 13 101 12 [1,4,0,9,3,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step212627 : Forces 13 101 12 [1,4,11,9,3,0,0,7,10,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x32629229482689062863103186),(715,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step378342 : Forces 13 101 14 [1,4,0,9,3,11,0,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378343 : Forces 13 101 14 [1,4,13,9,3,11,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step378344 : Forces 13 101 14 [1,4,0,9,3,11,13,7,10,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step378345 : Forces 13 101 14 [1,4,0,9,3,11,0,7,10,13,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step305358 : Forces 13 101 13 [1,4,0,9,3,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step378342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378344⟩, True.intro⟩, True.intro⟩, step378345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212628 : Forces 13 101 12 [1,4,0,9,3,11,0,7,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305358
  decide +kernel

theorem step378346 : Forces 13 101 14 [1,4,0,9,3,0,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378347 : Forces 13 101 14 [1,4,13,9,3,0,11,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step418999 : Forces 13 101 15 [1,4,0,9,3,13,11,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419000 : Forces 13 101 15 [1,4,14,9,3,13,11,7,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step419001 : Forces 13 101 15 [1,4,0,9,3,13,11,7,10,14,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step378348 : Forces 13 101 14 [1,4,0,9,3,13,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step418999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419002 : Forces 13 101 15 [1,4,0,9,3,0,11,7,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419003 : Forces 13 101 15 [1,4,14,9,3,0,11,7,10,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step419004 : Forces 13 101 15 [1,4,0,9,3,14,11,7,10,13,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step378349 : Forces 13 101 14 [1,4,0,9,3,0,11,7,10,13,6,2] [] Required := by
  refine splitGap ?_ step419002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419003⟩, True.intro⟩, True.intro⟩, step419004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305359 : Forces 13 101 13 [1,4,0,9,3,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step378346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378347⟩, True.intro⟩, True.intro⟩, step378348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212629 : Forces 13 101 12 [1,4,0,9,3,0,11,7,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305359
  decide +kernel

theorem step212630 : Forces 13 101 12 [1,4,0,9,3,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135866 : Forces 13 101 11 [1,4,0,9,3,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step212626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212627⟩, True.intro⟩, True.intro⟩, step212628⟩, step212629⟩, True.intro⟩, True.intro⟩, step212630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212631 : Forces 13 101 12 [1,4,0,9,3,0,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step212632 : Forces 13 101 12 [1,4,11,9,3,0,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step378350 : Forces 13 101 14 [1,4,0,9,3,11,0,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step378351 : Forces 13 101 14 [1,4,13,9,3,11,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step438768 : Forces 13 101 16 [1,4,0,9,3,11,13,7,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438769 : Forces 13 101 16 [1,4,15,9,3,11,13,7,0,10,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step438770 : Forces 13 101 16 [1,4,0,9,3,11,13,7,15,10,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step419005 : Forces 13 101 15 [1,4,0,9,3,11,13,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step438768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378352 : Forces 13 101 14 [1,4,0,9,3,11,13,7,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step419005
  decide +kernel

theorem step378353 : Forces 13 101 14 [1,4,0,9,3,11,0,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step305360 : Forces 13 101 13 [1,4,0,9,3,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step378350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378352⟩, True.intro⟩, step378353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212633 : Forces 13 101 12 [1,4,0,9,3,11,0,7,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step305360
  decide +kernel

theorem step212634 : Forces 13 101 12 [1,4,0,9,3,0,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step212635 : Forces 13 101 12 [1,4,0,9,3,0,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step135867 : Forces 13 101 11 [1,4,0,9,3,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step212631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212632⟩, True.intro⟩, True.intro⟩, step212633⟩, step212634⟩, True.intro⟩, step212635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75859 : Forces 13 101 10 [1,4,0,9,3,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step135862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135863⟩, True.intro⟩, True.intro⟩, step135864⟩, step135865⟩, True.intro⟩, step135866⟩, step135867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135868 : Forces 13 101 11 [1,4,0,0,3,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212636 : Forces 13 101 12 [1,4,10,0,3,9,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step212637 : Forces 13 101 12 [1,4,10,11,3,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step378354 : Forces 13 101 14 [1,4,10,0,3,9,11,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step378355 : Forces 13 101 14 [1,4,10,13,3,9,11,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step378356 : Forces 13 101 14 [1,4,10,0,3,9,11,7,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step378357 : Forces 13 101 14 [1,4,10,0,3,9,11,7,0,13,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step305361 : Forces 13 101 13 [1,4,10,0,3,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step378354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378356⟩, step378357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212638 : Forces 13 101 12 [1,4,10,0,3,9,11,7,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305361
  decide +kernel

theorem step378358 : Forces 13 101 14 [1,4,10,0,3,9,0,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378359 : Forces 13 101 14 [1,4,10,13,3,9,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c839841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step446804 : Forces 13 101 17 [1,4,10,0,3,9,13,7,11,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446805 : Forces 13 101 17 [1,4,10,16,3,9,13,7,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step446806 : Forces 13 101 17 [1,4,10,0,3,9,13,7,11,16,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step438771 : Forces 13 101 16 [1,4,10,0,3,9,13,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step446804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419006 : Forces 13 101 15 [1,4,10,0,3,9,13,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step438771
  decide +kernel

theorem step378360 : Forces 13 101 14 [1,4,10,0,3,9,13,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step419006
  decide +kernel

theorem step446807 : Forces 13 101 17 [1,4,10,0,3,9,0,7,11,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446808 : Forces 13 101 17 [1,4,10,16,3,9,0,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step446809 : Forces 13 101 17 [1,4,10,0,3,9,16,7,11,13,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step438772 : Forces 13 101 16 [1,4,10,0,3,9,0,7,11,13,6,2] [] Required := by
  refine splitGap ?_ step446807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446808⟩, True.intro⟩, True.intro⟩, step446809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419007 : Forces 13 101 15 [1,4,10,0,3,9,0,7,11,13,6,2] [] Required := by
  refine advance 0 3 ?_ step438772
  decide +kernel

theorem step378361 : Forces 13 101 14 [1,4,10,0,3,9,0,7,11,13,6,2] [] Required := by
  refine advance 1 3 ?_ step419007
  decide +kernel

theorem step305362 : Forces 13 101 13 [1,4,10,0,3,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step378358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378359⟩, True.intro⟩, True.intro⟩, step378360⟩, True.intro⟩, True.intro⟩, step378361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212639 : Forces 13 101 12 [1,4,10,0,3,9,0,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305362
  decide +kernel

theorem step378362 : Forces 13 101 14 [1,4,10,0,3,9,0,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378363 : Forces 13 101 14 [1,4,10,13,3,9,0,7,0,11,6,2] [] Required := by
  refine priced 2 [(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step446810 : Forces 13 101 17 [1,4,10,0,3,9,13,7,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446811 : Forces 13 101 17 [1,4,10,16,3,9,13,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step450680 : Forces 13 101 19 [1,4,10,0,3,9,13,7,16,11,6,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450681 : Forces 13 101 19 [1,4,10,18,3,9,13,7,16,11,6,2] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step449944 : Forces 13 101 18 [1,4,10,0,3,9,13,7,16,11,6,2] [] Required := by
  refine splitGap ?_ step450680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446812 : Forces 13 101 17 [1,4,10,0,3,9,13,7,16,11,6,2] [] Required := by
  refine advance 9 11 ?_ step449944
  decide +kernel

theorem step438773 : Forces 13 101 16 [1,4,10,0,3,9,13,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step446810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419008 : Forces 13 101 15 [1,4,10,0,3,9,13,7,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step438773
  decide +kernel

theorem step378364 : Forces 13 101 14 [1,4,10,0,3,9,13,7,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step419008
  decide +kernel

theorem step446813 : Forces 13 101 17 [1,4,10,0,3,9,0,7,13,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446814 : Forces 13 101 17 [1,4,10,16,3,9,0,7,13,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446815 : Forces 13 101 17 [1,4,10,0,3,9,16,7,13,11,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step438774 : Forces 13 101 16 [1,4,10,0,3,9,0,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step446813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446814⟩, True.intro⟩, True.intro⟩, step446815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419009 : Forces 13 101 15 [1,4,10,0,3,9,0,7,13,11,6,2] [] Required := by
  refine advance 0 3 ?_ step438774
  decide +kernel

theorem step378365 : Forces 13 101 14 [1,4,10,0,3,9,0,7,13,11,6,2] [] Required := by
  refine advance 1 3 ?_ step419009
  decide +kernel

theorem step305363 : Forces 13 101 13 [1,4,10,0,3,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step378362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378363⟩, True.intro⟩, True.intro⟩, step378364⟩, True.intro⟩, step378365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212640 : Forces 13 101 12 [1,4,10,0,3,9,0,7,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step305363
  decide +kernel

theorem step135869 : Forces 13 101 11 [1,4,10,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212637⟩, True.intro⟩, True.intro⟩, step212638⟩, True.intro⟩, step212639⟩, step212640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212641 : Forces 13 101 12 [1,4,0,10,3,9,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step212642 : Forces 13 101 12 [1,4,11,10,3,9,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step212643 : Forces 13 101 12 [1,4,0,10,3,9,11,7,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step212644 : Forces 13 101 12 [1,4,0,10,3,9,0,7,11,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step419010 : Forces 13 101 15 [1,4,0,10,3,9,0,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step419011 : Forces 13 101 15 [1,4,14,10,3,9,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step438775 : Forces 13 101 16 [1,4,0,10,3,9,14,7,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438776 : Forces 13 101 16 [1,4,15,10,3,9,14,7,0,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step438777 : Forces 13 101 16 [1,4,0,10,3,9,14,7,15,11,6,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step419012 : Forces 13 101 15 [1,4,0,10,3,9,14,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step438775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438778 : Forces 13 101 16 [1,4,0,10,3,9,0,7,14,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438779 : Forces 13 101 16 [1,4,15,10,3,9,0,7,14,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step438780 : Forces 13 101 16 [1,4,0,10,3,9,15,7,14,11,6,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step419013 : Forces 13 101 15 [1,4,0,10,3,9,0,7,14,11,6,2] [] Required := by
  refine splitGap ?_ step438778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378366 : Forces 13 101 14 [1,4,0,10,3,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step419010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419012⟩, True.intro⟩, step419013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305364 : Forces 13 101 13 [1,4,0,10,3,9,0,7,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step378366
  decide +kernel

theorem step212645 : Forces 13 101 12 [1,4,0,10,3,9,0,7,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step305364
  decide +kernel

theorem step135870 : Forces 13 101 11 [1,4,0,10,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212643⟩, True.intro⟩, step212644⟩, step212645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212646 : Forces 13 101 12 [1,4,0,0,3,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step378367 : Forces 13 101 14 [1,4,11,0,3,9,10,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step378368 : Forces 13 101 14 [1,4,11,13,3,9,10,7,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 29 ?_
  decide +kernel

theorem step419014 : Forces 13 101 15 [1,4,11,0,3,9,10,7,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419015 : Forces 13 101 15 [1,4,11,14,3,9,10,7,13,0,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step419016 : Forces 13 101 15 [1,4,11,0,3,9,10,7,13,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378369 : Forces 13 101 14 [1,4,11,0,3,9,10,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step419014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378370 : Forces 13 101 14 [1,4,11,0,3,9,10,7,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step305365 : Forces 13 101 13 [1,4,11,0,3,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step378367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378369⟩, step378370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212647 : Forces 13 101 12 [1,4,11,0,3,9,10,7,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305365
  decide +kernel

theorem step378371 : Forces 13 101 14 [1,4,0,11,3,9,10,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step378372 : Forces 13 101 14 [1,4,13,11,3,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step378373 : Forces 13 101 14 [1,4,0,11,3,9,10,7,13,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step378374 : Forces 13 101 14 [1,4,0,11,3,9,10,7,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step305366 : Forces 13 101 13 [1,4,0,11,3,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step378371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378373⟩, step378374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212648 : Forces 13 101 12 [1,4,0,11,3,9,10,7,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305366
  decide +kernel

theorem step378375 : Forces 13 101 14 [1,4,0,0,3,9,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378376 : Forces 13 101 14 [1,4,13,0,3,9,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step419017 : Forces 13 101 15 [1,4,0,13,3,9,10,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419018 : Forces 13 101 15 [1,4,14,13,3,9,10,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step419019 : Forces 13 101 15 [1,4,0,13,3,9,10,7,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378377 : Forces 13 101 14 [1,4,0,13,3,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step419017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378378 : Forces 13 101 14 [1,4,0,0,3,9,10,7,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step305367 : Forces 13 101 13 [1,4,0,0,3,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step378375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378376⟩, step378377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212649 : Forces 13 101 12 [1,4,0,0,3,9,10,7,11,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305367
  decide +kernel

theorem step212650 : Forces 13 101 12 [1,4,0,0,3,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step135871 : Forces 13 101 11 [1,4,0,0,3,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212647⟩, step212648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212649⟩, step212650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212651 : Forces 13 101 12 [1,4,0,0,3,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step378379 : Forces 13 101 14 [1,4,11,0,3,9,0,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378380 : Forces 13 101 14 [1,4,11,13,3,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step419020 : Forces 13 101 15 [1,4,11,0,3,9,13,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419021 : Forces 13 101 15 [1,4,11,14,3,9,13,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419022 : Forces 13 101 15 [1,4,11,0,3,9,13,7,10,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step378381 : Forces 13 101 14 [1,4,11,0,3,9,13,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step419020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419023 : Forces 13 101 15 [1,4,11,0,3,9,0,7,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419024 : Forces 13 101 15 [1,4,11,14,3,9,0,7,10,13,6,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step419025 : Forces 13 101 15 [1,4,11,0,3,9,14,7,10,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step378382 : Forces 13 101 14 [1,4,11,0,3,9,0,7,10,13,6,2] [] Required := by
  refine splitGap ?_ step419023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419024⟩, True.intro⟩, True.intro⟩, step419025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305368 : Forces 13 101 13 [1,4,11,0,3,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step378379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378380⟩, True.intro⟩, True.intro⟩, step378381⟩, True.intro⟩, True.intro⟩, step378382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212652 : Forces 13 101 12 [1,4,11,0,3,9,0,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305368
  decide +kernel

theorem step378383 : Forces 13 101 14 [1,4,0,11,3,9,0,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378384 : Forces 13 101 14 [1,4,13,11,3,9,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step378385 : Forces 13 101 14 [1,4,0,11,3,9,13,7,10,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step378386 : Forces 13 101 14 [1,4,0,11,3,9,0,7,10,13,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step305369 : Forces 13 101 13 [1,4,0,11,3,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step378383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378385⟩, True.intro⟩, True.intro⟩, step378386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212653 : Forces 13 101 12 [1,4,0,11,3,9,0,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305369
  decide +kernel

theorem step378387 : Forces 13 101 14 [1,4,0,0,3,9,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378388 : Forces 13 101 14 [1,4,13,0,3,9,11,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step419026 : Forces 13 101 15 [1,4,0,13,3,9,11,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419027 : Forces 13 101 15 [1,4,14,13,3,9,11,7,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step419028 : Forces 13 101 15 [1,4,0,13,3,9,11,7,10,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step378389 : Forces 13 101 14 [1,4,0,13,3,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step419026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378390 : Forces 13 101 14 [1,4,0,0,3,9,11,7,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step305370 : Forces 13 101 13 [1,4,0,0,3,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step378387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378388⟩, step378389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212654 : Forces 13 101 12 [1,4,0,0,3,9,11,7,10,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305370
  decide +kernel

theorem step212655 : Forces 13 101 12 [1,4,0,0,3,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135872 : Forces 13 101 11 [1,4,0,0,3,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step212651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212652⟩, step212653⟩, True.intro⟩, True.intro⟩, step212654⟩, True.intro⟩, True.intro⟩, step212655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212656 : Forces 13 101 12 [1,4,0,0,3,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212657 : Forces 13 101 12 [1,4,11,0,3,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step378391 : Forces 13 101 14 [1,4,0,11,3,9,0,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step378392 : Forces 13 101 14 [1,4,13,11,3,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step438781 : Forces 13 101 16 [1,4,0,11,3,9,13,7,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438782 : Forces 13 101 16 [1,4,15,11,3,9,13,7,0,10,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step438783 : Forces 13 101 16 [1,4,0,11,3,9,13,7,15,10,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step419029 : Forces 13 101 15 [1,4,0,11,3,9,13,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step438781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378393 : Forces 13 101 14 [1,4,0,11,3,9,13,7,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step419029
  decide +kernel

theorem step378394 : Forces 13 101 14 [1,4,0,11,3,9,0,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step305371 : Forces 13 101 13 [1,4,0,11,3,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step378391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378393⟩, True.intro⟩, step378394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212658 : Forces 13 101 12 [1,4,0,11,3,9,0,7,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step305371
  decide +kernel

theorem step212659 : Forces 13 101 12 [1,4,0,0,3,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step212660 : Forces 13 101 12 [1,4,0,0,3,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step135873 : Forces 13 101 11 [1,4,0,0,3,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step212656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212657⟩, step212658⟩, True.intro⟩, True.intro⟩, step212659⟩, True.intro⟩, step212660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75860 : Forces 13 101 10 [1,4,0,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step135868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135869⟩, step135870⟩, True.intro⟩, True.intro⟩, step135871⟩, True.intro⟩, step135872⟩, step135873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135874 : Forces 13 101 11 [1,4,0,0,3,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212661 : Forces 13 101 12 [1,4,10,0,3,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212662 : Forces 13 101 12 [1,4,10,11,3,0,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212663 : Forces 13 101 12 [1,4,10,0,3,11,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step305372 : Forces 13 101 13 [1,4,10,0,3,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305373 : Forces 13 101 13 [1,4,10,12,3,0,9,7,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step305374 : Forces 13 101 13 [1,4,10,0,3,12,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step305375 : Forces 13 101 13 [1,4,10,0,3,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step212664 : Forces 13 101 12 [1,4,10,0,3,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step305372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305373⟩, True.intro⟩, step305374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305376 : Forces 13 101 13 [1,4,10,0,3,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step305377 : Forces 13 101 13 [1,4,10,12,3,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step305378 : Forces 13 101 13 [1,4,10,0,3,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step305379 : Forces 13 101 13 [1,4,10,0,3,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212665 : Forces 13 101 12 [1,4,10,0,3,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step305376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305377⟩, True.intro⟩, step305378⟩, True.intro⟩, True.intro⟩, step305379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135875 : Forces 13 101 11 [1,4,10,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212662⟩, True.intro⟩, step212663⟩, True.intro⟩, True.intro⟩, step212664⟩, step212665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212666 : Forces 13 101 12 [1,4,0,10,3,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step212667 : Forces 13 101 12 [1,4,11,10,3,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step305380 : Forces 13 101 13 [1,4,0,10,3,11,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step305381 : Forces 13 101 13 [1,4,12,10,3,11,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step305382 : Forces 13 101 13 [1,4,0,10,3,11,9,7,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step305383 : Forces 13 101 13 [1,4,0,10,3,11,9,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step212668 : Forces 13 101 12 [1,4,0,10,3,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step305380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305382⟩, step305383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305384 : Forces 13 101 13 [1,4,0,10,3,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305385 : Forces 13 101 13 [1,4,12,10,3,0,9,7,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step305386 : Forces 13 101 13 [1,4,0,10,3,12,9,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step305387 : Forces 13 101 13 [1,4,0,10,3,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step212669 : Forces 13 101 12 [1,4,0,10,3,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step305384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305385⟩, True.intro⟩, True.intro⟩, step305386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305388 : Forces 13 101 13 [1,4,0,10,3,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305389 : Forces 13 101 13 [1,4,12,10,3,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step419030 : Forces 13 101 15 [1,4,0,10,3,12,9,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419031 : Forces 13 101 15 [1,4,14,10,3,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419032 : Forces 13 101 15 [1,4,0,10,3,12,9,7,14,11,6,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step378395 : Forces 13 101 14 [1,4,0,10,3,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step419030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305390 : Forces 13 101 13 [1,4,0,10,3,12,9,7,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step378395
  decide +kernel

theorem step305391 : Forces 13 101 13 [1,4,0,10,3,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212670 : Forces 13 101 12 [1,4,0,10,3,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step305388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305389⟩, True.intro⟩, True.intro⟩, step305390⟩, True.intro⟩, True.intro⟩, step305391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135876 : Forces 13 101 11 [1,4,0,10,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212667⟩, True.intro⟩, True.intro⟩, step212668⟩, True.intro⟩, True.intro⟩, step212669⟩, step212670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212671 : Forces 13 101 12 [1,4,0,0,3,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step212672 : Forces 13 101 12 [1,4,11,0,3,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step305392 : Forces 13 101 13 [1,4,0,11,3,10,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step305393 : Forces 13 101 13 [1,4,12,11,3,10,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step305394 : Forces 13 101 13 [1,4,0,11,3,10,9,7,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step438784 : Forces 13 101 16 [1,4,0,11,3,10,9,7,0,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438785 : Forces 13 101 16 [1,4,15,11,3,10,9,7,0,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438786 : Forces 13 101 16 [1,4,0,11,3,10,9,7,15,12,6,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step419033 : Forces 13 101 15 [1,4,0,11,3,10,9,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step438784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378396 : Forces 13 101 14 [1,4,0,11,3,10,9,7,0,12,6,2] [] Required := by
  refine advance 3 5 ?_ step419033
  decide +kernel

theorem step305395 : Forces 13 101 13 [1,4,0,11,3,10,9,7,0,12,6,2] [] Required := by
  refine advance 4 6 ?_ step378396
  decide +kernel

theorem step212673 : Forces 13 101 12 [1,4,0,11,3,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step305392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305394⟩, step305395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305396 : Forces 13 101 13 [1,4,0,0,3,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305397 : Forces 13 101 13 [1,4,12,0,3,10,9,7,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step305398 : Forces 13 101 13 [1,4,0,12,3,10,9,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step305399 : Forces 13 101 13 [1,4,0,0,3,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step212674 : Forces 13 101 12 [1,4,0,0,3,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step305396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305397⟩, step305398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212675 : Forces 13 101 12 [1,4,0,0,3,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step135877 : Forces 13 101 11 [1,4,0,0,3,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212672⟩, step212673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212674⟩, step212675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212676 : Forces 13 101 12 [1,4,0,0,3,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212677 : Forces 13 101 12 [1,4,11,0,3,0,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step305400 : Forces 13 101 13 [1,4,0,11,3,0,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305401 : Forces 13 101 13 [1,4,12,11,3,0,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step305402 : Forces 13 101 13 [1,4,0,11,3,12,9,7,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step378397 : Forces 13 101 14 [1,4,0,11,3,0,9,7,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step378398 : Forces 13 101 14 [1,4,13,11,3,0,9,7,10,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step378399 : Forces 13 101 14 [1,4,0,11,3,13,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step305403 : Forces 13 101 13 [1,4,0,11,3,0,9,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step378397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378398⟩, True.intro⟩, True.intro⟩, step378399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212678 : Forces 13 101 12 [1,4,0,11,3,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step305400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305401⟩, True.intro⟩, True.intro⟩, step305402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305404 : Forces 13 101 13 [1,4,0,0,3,11,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305405 : Forces 13 101 13 [1,4,12,0,3,11,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step305406 : Forces 13 101 13 [1,4,0,12,3,11,9,7,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305407 : Forces 13 101 13 [1,4,0,0,3,11,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step212679 : Forces 13 101 12 [1,4,0,0,3,11,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step305404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305405⟩, step305406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212680 : Forces 13 101 12 [1,4,0,0,3,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135878 : Forces 13 101 11 [1,4,0,0,3,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step212676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212677⟩, step212678⟩, True.intro⟩, step212679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135879 : Forces 13 101 11 [1,4,0,0,3,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step75861 : Forces 13 101 10 [1,4,0,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step135874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135875⟩, step135876⟩, True.intro⟩, step135877⟩, True.intro⟩, True.intro⟩, step135878⟩, step135879⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
