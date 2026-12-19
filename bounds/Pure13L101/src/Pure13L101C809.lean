import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31911 : Forces 13 101 9 [1,3,0,6,5,0,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31912 : Forces 13 101 9 [1,3,8,6,5,0,7,0,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31913 : Forces 13 101 9 [1,3,0,6,5,8,7,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step31914 : Forces 13 101 9 [1,3,0,6,5,0,7,8,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x65964c4a0524e44831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step67785 : Forces 13 101 10 [1,3,0,6,5,0,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67786 : Forces 13 101 10 [1,3,9,6,5,0,7,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step67787 : Forces 13 101 10 [1,3,0,6,5,9,7,0,8,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step67788 : Forces 13 101 10 [1,3,0,6,5,0,7,9,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step124040 : Forces 13 101 11 [1,3,0,6,5,0,7,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124041 : Forces 13 101 11 [1,3,10,6,5,0,7,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124042 : Forces 13 101 11 [1,3,0,6,5,10,7,0,8,9,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step124043 : Forces 13 101 11 [1,3,0,6,5,0,7,10,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step367523 : Forces 13 101 14 [1,3,0,6,5,0,7,0,8,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367524 : Forces 13 101 14 [1,3,13,6,5,0,7,0,8,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413392 : Forces 13 101 15 [1,3,0,6,5,13,7,0,8,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413393 : Forces 13 101 15 [1,3,14,6,5,13,7,0,8,9,10,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step413394 : Forces 13 101 15 [1,3,0,6,5,13,7,14,8,9,10,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step367525 : Forces 13 101 14 [1,3,0,6,5,13,7,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step413392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367526 : Forces 13 101 14 [1,3,0,6,5,0,7,13,8,9,10,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287595 : Forces 13 101 13 [1,3,0,6,5,0,7,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step367523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367524⟩, True.intro⟩, True.intro⟩, step367525⟩, True.intro⟩, step367526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197999 : Forces 13 101 12 [1,3,0,6,5,0,7,0,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step287595
  decide +kernel

theorem step124044 : Forces 13 101 11 [1,3,0,6,5,0,7,0,8,9,10,2] [] Required := by
  refine advance 3 5 ?_ step197999
  decide +kernel

theorem step67789 : Forces 13 101 10 [1,3,0,6,5,0,7,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step124040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124041⟩, True.intro⟩, True.intro⟩, step124042⟩, True.intro⟩, step124043⟩, True.intro⟩, True.intro⟩, step124044⟩, True.intro⟩
  decide +kernel

theorem step67790 : Forces 13 101 10 [1,3,0,6,5,0,7,0,8,0,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31915 : Forces 13 101 9 [1,3,0,6,5,0,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67786⟩, True.intro⟩, True.intro⟩, step67787⟩, True.intro⟩, step67788⟩, True.intro⟩, step67789⟩, step67790⟩, True.intro⟩
  decide +kernel

theorem step67791 : Forces 13 101 10 [1,3,0,6,5,0,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67792 : Forces 13 101 10 [1,3,9,6,5,0,7,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step67793 : Forces 13 101 10 [1,3,0,6,5,9,7,0,0,8,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step67794 : Forces 13 101 10 [1,3,0,6,5,0,7,9,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step124045 : Forces 13 101 11 [1,3,0,6,5,0,7,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124046 : Forces 13 101 11 [1,3,10,6,5,0,7,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124047 : Forces 13 101 11 [1,3,0,6,5,10,7,0,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step124048 : Forces 13 101 11 [1,3,0,6,5,0,7,10,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step367527 : Forces 13 101 14 [1,3,0,6,5,0,7,0,9,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367528 : Forces 13 101 14 [1,3,13,6,5,0,7,0,9,8,10,2] [] Required := by
  refine collision 1 5 8 11 27 ?_
  decide +kernel

theorem step367529 : Forces 13 101 14 [1,3,0,6,5,13,7,0,9,8,10,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step367530 : Forces 13 101 14 [1,3,0,6,5,0,7,13,9,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step287596 : Forces 13 101 13 [1,3,0,6,5,0,7,0,9,8,10,2] [] Required := by
  refine splitGap ?_ step367527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367528⟩, True.intro⟩, True.intro⟩, step367529⟩, True.intro⟩, step367530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198000 : Forces 13 101 12 [1,3,0,6,5,0,7,0,9,8,10,2] [] Required := by
  refine advance 10 12 ?_ step287596
  decide +kernel

theorem step124049 : Forces 13 101 11 [1,3,0,6,5,0,7,0,9,8,10,2] [] Required := by
  refine advance 3 5 ?_ step198000
  decide +kernel

theorem step67795 : Forces 13 101 10 [1,3,0,6,5,0,7,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step124045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124046⟩, True.intro⟩, True.intro⟩, step124047⟩, True.intro⟩, step124048⟩, True.intro⟩, True.intro⟩, step124049⟩, True.intro⟩
  decide +kernel

theorem step67796 : Forces 13 101 10 [1,3,0,6,5,0,7,0,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31916 : Forces 13 101 9 [1,3,0,6,5,0,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67792⟩, True.intro⟩, True.intro⟩, step67793⟩, True.intro⟩, step67794⟩, step67795⟩, True.intro⟩, step67796⟩, True.intro⟩
  decide +kernel

theorem step67797 : Forces 13 101 10 [1,3,0,6,5,0,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67798 : Forces 13 101 10 [1,3,9,6,5,0,7,0,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step67799 : Forces 13 101 10 [1,3,0,6,5,9,7,0,0,0,8,2] [] Required := by
  refine priced 9997 [(392,p 0x196592907128309414420834618830c2),(588,p 0xcb2a928388418420a2c518828c2),(785,p 0xaa64210),(392,p 0x2a4a52),(784,p 0x5294)] ?_
  decide +kernel

theorem step287597 : Forces 13 101 13 [1,3,0,6,5,0,7,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287598 : Forces 13 101 13 [1,3,12,6,5,0,7,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step287599 : Forces 13 101 13 [1,3,0,6,5,12,7,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step367531 : Forces 13 101 14 [1,3,0,6,5,0,7,9,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367532 : Forces 13 101 14 [1,3,13,6,5,0,7,9,12,0,8,2] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step413395 : Forces 13 101 15 [1,3,0,6,5,13,7,9,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413396 : Forces 13 101 15 [1,3,14,6,5,13,7,9,12,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step413397 : Forces 13 101 15 [1,3,0,6,5,13,7,9,12,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step367533 : Forces 13 101 14 [1,3,0,6,5,13,7,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step413395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367534 : Forces 13 101 14 [1,3,0,6,5,0,7,9,12,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step287600 : Forces 13 101 13 [1,3,0,6,5,0,7,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step367531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367532⟩, True.intro⟩, True.intro⟩, step367533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367535 : Forces 13 101 14 [1,3,0,6,5,0,7,9,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367536 : Forces 13 101 14 [1,3,13,6,5,0,7,9,0,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step367537 : Forces 13 101 14 [1,3,0,6,5,13,7,9,0,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step367538 : Forces 13 101 14 [1,3,0,6,5,0,7,9,13,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287601 : Forces 13 101 13 [1,3,0,6,5,0,7,9,0,12,8,2] [] Required := by
  refine splitGap ?_ step367535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367536⟩, True.intro⟩, True.intro⟩, step367537⟩, True.intro⟩, True.intro⟩, step367538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198001 : Forces 13 101 12 [1,3,0,6,5,0,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step287597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287598⟩, True.intro⟩, True.intro⟩, step287599⟩, True.intro⟩, True.intro⟩, step287600⟩, step287601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124050 : Forces 13 101 11 [1,3,0,6,5,0,7,9,0,0,8,2] [] Required := by
  refine advance 3 5 ?_ step198001
  decide +kernel

theorem step67800 : Forces 13 101 10 [1,3,0,6,5,0,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124050
  decide +kernel

theorem step287602 : Forces 13 101 13 [1,3,0,6,5,0,7,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287603 : Forces 13 101 13 [1,3,12,6,5,0,7,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step287604 : Forces 13 101 13 [1,3,0,6,5,12,7,0,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step367539 : Forces 13 101 14 [1,3,0,6,5,0,7,12,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367540 : Forces 13 101 14 [1,3,13,6,5,0,7,12,9,0,8,2] [] Required := by
  refine collision 0 5 6 9 28 ?_
  decide +kernel

theorem step413398 : Forces 13 101 15 [1,3,0,6,5,13,7,12,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413399 : Forces 13 101 15 [1,3,14,6,5,13,7,12,9,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step413400 : Forces 13 101 15 [1,3,0,6,5,13,7,12,9,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step367541 : Forces 13 101 14 [1,3,0,6,5,13,7,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step413398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367542 : Forces 13 101 14 [1,3,0,6,5,0,7,12,9,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step287605 : Forces 13 101 13 [1,3,0,6,5,0,7,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step367539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367540⟩, True.intro⟩, True.intro⟩, step367541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367543 : Forces 13 101 14 [1,3,0,6,5,0,7,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367544 : Forces 13 101 14 [1,3,13,6,5,0,7,0,9,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step367545 : Forces 13 101 14 [1,3,0,6,5,13,7,0,9,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step367546 : Forces 13 101 14 [1,3,0,6,5,0,7,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287606 : Forces 13 101 13 [1,3,0,6,5,0,7,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step367543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367544⟩, True.intro⟩, True.intro⟩, step367545⟩, True.intro⟩, step367546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198002 : Forces 13 101 12 [1,3,0,6,5,0,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step287602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287603⟩, True.intro⟩, True.intro⟩, step287604⟩, True.intro⟩, step287605⟩, True.intro⟩, step287606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124051 : Forces 13 101 11 [1,3,0,6,5,0,7,0,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step198002
  decide +kernel

theorem step67801 : Forces 13 101 10 [1,3,0,6,5,0,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124051
  decide +kernel

theorem step287607 : Forces 13 101 13 [1,3,0,6,5,0,7,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287608 : Forces 13 101 13 [1,3,12,6,5,0,7,0,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step287609 : Forces 13 101 13 [1,3,0,6,5,12,7,0,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step287610 : Forces 13 101 13 [1,3,0,6,5,0,7,12,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step367547 : Forces 13 101 14 [1,3,0,6,5,0,7,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367548 : Forces 13 101 14 [1,3,13,6,5,0,7,0,12,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step367549 : Forces 13 101 14 [1,3,0,6,5,13,7,0,12,9,8,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step413401 : Forces 13 101 15 [1,3,0,6,5,0,7,13,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413402 : Forces 13 101 15 [1,3,14,6,5,0,7,13,12,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413403 : Forces 13 101 15 [1,3,0,6,5,14,7,13,12,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step367550 : Forces 13 101 14 [1,3,0,6,5,0,7,13,12,9,8,2] [] Required := by
  refine splitGap ?_ step413401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413402⟩, True.intro⟩, True.intro⟩, step413403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287611 : Forces 13 101 13 [1,3,0,6,5,0,7,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step367547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367548⟩, True.intro⟩, True.intro⟩, step367549⟩, True.intro⟩, step367550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198003 : Forces 13 101 12 [1,3,0,6,5,0,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step287607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287608⟩, True.intro⟩, True.intro⟩, step287609⟩, True.intro⟩, step287610⟩, step287611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124052 : Forces 13 101 11 [1,3,0,6,5,0,7,0,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step198003
  decide +kernel

theorem step67802 : Forces 13 101 10 [1,3,0,6,5,0,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124052
  decide +kernel

theorem step31917 : Forces 13 101 9 [1,3,0,6,5,0,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step67797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67798⟩, True.intro⟩, True.intro⟩, step67799⟩, True.intro⟩, step67800⟩, step67801⟩, step67802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14390 : Forces 13 101 8 [1,3,0,6,5,0,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31912⟩, True.intro⟩, True.intro⟩, step31913⟩, True.intro⟩, step31914⟩, step31915⟩, step31916⟩, step31917⟩, True.intro⟩
  decide +kernel

theorem step31918 : Forces 13 101 9 [1,3,0,6,5,0,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31919 : Forces 13 101 9 [1,3,8,6,5,0,0,7,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31920 : Forces 13 101 9 [1,3,0,6,5,8,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step31921 : Forces 13 101 9 [1,3,0,6,5,0,8,7,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x65964c4a0524e44831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step31922 : Forces 13 101 9 [1,3,0,6,5,0,0,7,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step67803 : Forces 13 101 10 [1,3,0,6,5,0,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67804 : Forces 13 101 10 [1,3,9,6,5,0,0,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step67805 : Forces 13 101 10 [1,3,0,6,5,9,0,7,0,8,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step67806 : Forces 13 101 10 [1,3,0,6,5,0,9,7,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step67807 : Forces 13 101 10 [1,3,0,6,5,0,0,7,9,8,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step67808 : Forces 13 101 10 [1,3,0,6,5,0,0,7,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step31923 : Forces 13 101 9 [1,3,0,6,5,0,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step67803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67804⟩, True.intro⟩, True.intro⟩, step67805⟩, step67806⟩, True.intro⟩, step67807⟩, True.intro⟩, step67808⟩, True.intro⟩
  decide +kernel

theorem step67809 : Forces 13 101 10 [1,3,0,6,5,0,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67810 : Forces 13 101 10 [1,3,9,6,5,0,0,7,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step67811 : Forces 13 101 10 [1,3,0,6,5,9,0,7,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step287612 : Forces 13 101 13 [1,3,0,6,5,0,9,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287613 : Forces 13 101 13 [1,3,12,6,5,0,9,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step287614 : Forces 13 101 13 [1,3,0,6,5,12,9,7,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step367551 : Forces 13 101 14 [1,3,0,6,5,0,9,7,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367552 : Forces 13 101 14 [1,3,13,6,5,0,9,7,12,0,8,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step367553 : Forces 13 101 14 [1,3,0,6,5,13,9,7,12,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step413404 : Forces 13 101 15 [1,3,0,6,5,0,9,7,12,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413405 : Forces 13 101 15 [1,3,14,6,5,0,9,7,12,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step413406 : Forces 13 101 15 [1,3,0,6,5,14,9,7,12,13,8,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step367554 : Forces 13 101 14 [1,3,0,6,5,0,9,7,12,13,8,2] [] Required := by
  refine splitGap ?_ step413404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413405⟩, True.intro⟩, True.intro⟩, step413406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287615 : Forces 13 101 13 [1,3,0,6,5,0,9,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step367551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367552⟩, True.intro⟩, True.intro⟩, step367553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367555 : Forces 13 101 14 [1,3,0,6,5,0,9,7,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367556 : Forces 13 101 14 [1,3,13,6,5,0,9,7,0,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step367557 : Forces 13 101 14 [1,3,0,6,5,13,9,7,0,12,8,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step367558 : Forces 13 101 14 [1,3,0,6,5,0,9,7,13,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step287616 : Forces 13 101 13 [1,3,0,6,5,0,9,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step367555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367556⟩, True.intro⟩, True.intro⟩, step367557⟩, True.intro⟩, True.intro⟩, step367558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198004 : Forces 13 101 12 [1,3,0,6,5,0,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step287612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287613⟩, True.intro⟩, True.intro⟩, step287614⟩, True.intro⟩, True.intro⟩, step287615⟩, step287616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124053 : Forces 13 101 11 [1,3,0,6,5,0,9,7,0,0,8,2] [] Required := by
  refine advance 3 5 ?_ step198004
  decide +kernel

theorem step67812 : Forces 13 101 10 [1,3,0,6,5,0,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124053
  decide +kernel

theorem step287617 : Forces 13 101 13 [1,3,0,6,5,0,0,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step287618 : Forces 13 101 13 [1,3,12,6,5,0,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287619 : Forces 13 101 13 [1,3,0,6,5,12,0,7,9,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730839441c834618830c2),(454,p 0xc98a48c520a92730839441c834518828c2)] ?_
  decide +kernel

theorem step367559 : Forces 13 101 14 [1,3,0,6,5,0,12,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367560 : Forces 13 101 14 [1,3,13,6,5,0,12,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367561 : Forces 13 101 14 [1,3,0,6,5,13,12,7,9,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step367562 : Forces 13 101 14 [1,3,0,6,5,0,12,7,9,13,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step287620 : Forces 13 101 13 [1,3,0,6,5,0,12,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step367559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367560⟩, True.intro⟩, True.intro⟩, step367561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367563 : Forces 13 101 14 [1,3,0,6,5,0,0,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367564 : Forces 13 101 14 [1,3,13,6,5,0,0,7,9,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step413407 : Forces 13 101 15 [1,3,0,6,5,13,0,7,9,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413408 : Forces 13 101 15 [1,3,14,6,5,13,0,7,9,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step413409 : Forces 13 101 15 [1,3,0,6,5,13,14,7,9,12,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step367565 : Forces 13 101 14 [1,3,0,6,5,13,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step413407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367566 : Forces 13 101 14 [1,3,0,6,5,0,13,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step287621 : Forces 13 101 13 [1,3,0,6,5,0,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step367563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367564⟩, True.intro⟩, True.intro⟩, step367565⟩, step367566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198005 : Forces 13 101 12 [1,3,0,6,5,0,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step287617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287618⟩, True.intro⟩, True.intro⟩, step287619⟩, step287620⟩, True.intro⟩, True.intro⟩, step287621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124054 : Forces 13 101 11 [1,3,0,6,5,0,0,7,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step198005
  decide +kernel

theorem step67813 : Forces 13 101 10 [1,3,0,6,5,0,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124054
  decide +kernel

theorem step287622 : Forces 13 101 13 [1,3,0,6,5,0,0,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step287623 : Forces 13 101 13 [1,3,12,6,5,0,0,7,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xc9894134c83143988),(1,p 0xc9294134473143188),(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step287624 : Forces 13 101 13 [1,3,0,6,5,12,0,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step287625 : Forces 13 101 13 [1,3,0,6,5,0,12,7,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step287626 : Forces 13 101 13 [1,3,0,6,5,0,0,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198006 : Forces 13 101 12 [1,3,0,6,5,0,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step287622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287623⟩, True.intro⟩, True.intro⟩, step287624⟩, step287625⟩, True.intro⟩, step287626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124055 : Forces 13 101 11 [1,3,0,6,5,0,0,7,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step198006
  decide +kernel

theorem step67814 : Forces 13 101 10 [1,3,0,6,5,0,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124055
  decide +kernel

theorem step31924 : Forces 13 101 9 [1,3,0,6,5,0,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step67809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67810⟩, True.intro⟩, True.intro⟩, step67811⟩, step67812⟩, True.intro⟩, step67813⟩, step67814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14391 : Forces 13 101 8 [1,3,0,6,5,0,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step31918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31919⟩, True.intro⟩, True.intro⟩, step31920⟩, step31921⟩, True.intro⟩, step31922⟩, step31923⟩, step31924⟩, True.intro⟩
  decide +kernel

end Pure13L101
