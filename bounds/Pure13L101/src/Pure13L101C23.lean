import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22095 : Forces 13 101 9 [1,2,0,0,0,7,0,4,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22096 : Forces 13 101 9 [1,2,8,0,0,7,0,4,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49877 : Forces 13 101 10 [1,2,0,8,0,7,0,4,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49878 : Forces 13 101 10 [1,2,9,8,0,7,0,4,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49879 : Forces 13 101 10 [1,2,0,8,9,7,0,4,0,0,5,6] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step100493 : Forces 13 101 11 [1,2,0,8,0,7,9,4,0,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100494 : Forces 13 101 11 [1,2,10,8,0,7,9,4,0,0,5,6] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step100495 : Forces 13 101 11 [1,2,0,8,10,7,9,4,0,0,5,6] [] Required := by
  refine priced 9999 [(294,p 0x65931281693894984a4a34518828c2),(147,p 0x1964c4a0524e2c518828c2),(441,p 0x1964b4a04a4e2c518828c2),(589,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step100496 : Forces 13 101 11 [1,2,0,8,0,7,9,4,10,0,5,6] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step253184 : Forces 13 101 13 [1,2,0,8,0,7,9,4,0,10,5,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253185 : Forces 13 101 13 [1,2,12,8,0,7,9,4,0,10,5,6] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253186 : Forces 13 101 13 [1,2,0,8,12,7,9,4,0,10,5,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step253187 : Forces 13 101 13 [1,2,0,8,0,7,9,4,12,10,5,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step165809 : Forces 13 101 12 [1,2,0,8,0,7,9,4,0,10,5,6] [] Required := by
  refine splitGap ?_ step253184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253185⟩, True.intro⟩, step253186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100497 : Forces 13 101 11 [1,2,0,8,0,7,9,4,0,10,5,6] [] Required := by
  refine advance 10 12 ?_ step165809
  decide +kernel

theorem step49880 : Forces 13 101 10 [1,2,0,8,0,7,9,4,0,0,5,6] [] Required := by
  refine splitGap ?_ step100493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100494⟩, True.intro⟩, step100495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100496⟩, step100497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49881 : Forces 13 101 10 [1,2,0,8,0,7,0,4,9,0,5,6] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step100498 : Forces 13 101 11 [1,2,0,8,0,7,0,4,0,9,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100499 : Forces 13 101 11 [1,2,10,8,0,7,0,4,0,9,5,6] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step100500 : Forces 13 101 11 [1,2,0,8,10,7,0,4,0,9,5,6] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100501 : Forces 13 101 11 [1,2,0,8,0,7,10,4,0,9,5,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100502 : Forces 13 101 11 [1,2,0,8,0,7,0,4,10,9,5,6] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step49882 : Forces 13 101 10 [1,2,0,8,0,7,0,4,0,9,5,6] [] Required := by
  refine splitGap ?_ step100498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100499⟩, True.intro⟩, step100500⟩, True.intro⟩, step100501⟩, True.intro⟩, step100502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22097 : Forces 13 101 9 [1,2,0,8,0,7,0,4,0,0,5,6] [] Required := by
  refine splitGap ?_ step49877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49878⟩, True.intro⟩, step49879⟩, True.intro⟩, step49880⟩, True.intro⟩, step49881⟩, step49882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49883 : Forces 13 101 10 [1,2,0,0,8,7,0,4,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49884 : Forces 13 101 10 [1,2,9,0,8,7,0,4,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49885 : Forces 13 101 10 [1,2,0,9,8,7,0,4,0,0,5,6] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49886 : Forces 13 101 10 [1,2,0,0,8,7,9,4,0,0,5,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49887 : Forces 13 101 10 [1,2,0,0,8,7,0,4,9,0,5,6] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41524e612728d34618830c2),(555,p 0x19314916a41324e610728d24418820c2)] ?_
  decide +kernel

theorem step100503 : Forces 13 101 11 [1,2,0,0,8,7,0,4,0,9,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100504 : Forces 13 101 11 [1,2,10,0,8,7,0,4,0,9,5,6] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step100505 : Forces 13 101 11 [1,2,0,10,8,7,0,4,0,9,5,6] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100506 : Forces 13 101 11 [1,2,0,0,8,7,10,4,0,9,5,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100507 : Forces 13 101 11 [1,2,0,0,8,7,0,4,10,9,5,6] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step49888 : Forces 13 101 10 [1,2,0,0,8,7,0,4,0,9,5,6] [] Required := by
  refine splitGap ?_ step100503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100504⟩, step100505⟩, True.intro⟩, True.intro⟩, step100506⟩, True.intro⟩, step100507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22098 : Forces 13 101 9 [1,2,0,0,8,7,0,4,0,0,5,6] [] Required := by
  refine splitGap ?_ step49883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49884⟩, step49885⟩, True.intro⟩, True.intro⟩, step49886⟩, True.intro⟩, step49887⟩, step49888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22099 : Forces 13 101 9 [1,2,0,0,0,7,8,4,0,0,5,6] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22100 : Forces 13 101 9 [1,2,0,0,0,7,0,4,8,0,5,6] [] Required := by
  refine priced 10003 [(513,p 0x32629231482a51cc4cf34618830c2),(513,p 0x3262922d482649cc3cd24418820c2),(256,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step49889 : Forces 13 101 10 [1,2,0,0,0,7,0,4,0,8,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49890 : Forces 13 101 10 [1,2,9,0,0,7,0,4,0,8,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100508 : Forces 13 101 11 [1,2,0,9,0,7,0,4,0,8,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100509 : Forces 13 101 11 [1,2,10,9,0,7,0,4,0,8,5,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step100510 : Forces 13 101 11 [1,2,0,9,10,7,0,4,0,8,5,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step253188 : Forces 13 101 13 [1,2,0,9,0,7,10,4,0,8,5,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253189 : Forces 13 101 13 [1,2,12,9,0,7,10,4,0,8,5,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step253190 : Forces 13 101 13 [1,2,0,9,12,7,10,4,0,8,5,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step253191 : Forces 13 101 13 [1,2,0,9,0,7,10,4,12,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step165810 : Forces 13 101 12 [1,2,0,9,0,7,10,4,0,8,5,6] [] Required := by
  refine splitGap ?_ step253188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253189⟩, True.intro⟩, step253190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100511 : Forces 13 101 11 [1,2,0,9,0,7,10,4,0,8,5,6] [] Required := by
  refine advance 10 12 ?_ step165810
  decide +kernel

theorem step100512 : Forces 13 101 11 [1,2,0,9,0,7,0,4,10,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49891 : Forces 13 101 10 [1,2,0,9,0,7,0,4,0,8,5,6] [] Required := by
  refine splitGap ?_ step100508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100509⟩, True.intro⟩, step100510⟩, True.intro⟩, step100511⟩, True.intro⟩, step100512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100513 : Forces 13 101 11 [1,2,0,0,9,7,0,4,0,8,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100514 : Forces 13 101 11 [1,2,10,0,9,7,0,4,0,8,5,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100515 : Forces 13 101 11 [1,2,0,10,9,7,0,4,0,8,5,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100516 : Forces 13 101 11 [1,2,0,0,9,7,10,4,0,8,5,6] [] Required := by
  refine priced 9999 [(392,p 0x3262502d2714931134618830c2),(196,p 0x3262502d271493112c518828c2),(1177,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step100517 : Forces 13 101 11 [1,2,0,0,9,7,0,4,10,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step49892 : Forces 13 101 10 [1,2,0,0,9,7,0,4,0,8,5,6] [] Required := by
  refine splitGap ?_ step100513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100514⟩, step100515⟩, True.intro⟩, True.intro⟩, step100516⟩, True.intro⟩, step100517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49893 : Forces 13 101 10 [1,2,0,0,0,7,9,4,0,8,5,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step49894 : Forces 13 101 10 [1,2,0,0,0,7,0,4,9,8,5,6] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step22101 : Forces 13 101 9 [1,2,0,0,0,7,0,4,0,8,5,6] [] Required := by
  refine splitGap ?_ step49889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49890⟩, step49891⟩, step49892⟩, True.intro⟩, step49893⟩, True.intro⟩, step49894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10377 : Forces 13 101 8 [1,2,0,0,0,7,0,4,0,0,5,6] [] Required := by
  refine splitGap ?_ step22095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22096⟩, step22097⟩, step22098⟩, True.intro⟩, step22099⟩, True.intro⟩, step22100⟩, step22101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10378 : Forces 13 101 8 [1,2,0,0,0,0,7,4,0,0,5,6] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step10379 : Forces 13 101 8 [1,2,0,0,0,0,0,4,7,0,5,6] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step22102 : Forces 13 101 9 [1,2,0,0,0,0,0,4,0,7,5,6] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22103 : Forces 13 101 9 [1,2,8,0,0,0,0,4,0,7,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49895 : Forces 13 101 10 [1,2,0,8,0,0,0,4,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step49896 : Forces 13 101 10 [1,2,9,8,0,0,0,4,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49897 : Forces 13 101 10 [1,2,0,8,9,0,0,4,0,7,5,6] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step100518 : Forces 13 101 11 [1,2,0,8,0,9,0,4,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100519 : Forces 13 101 11 [1,2,10,8,0,9,0,4,0,7,5,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step100520 : Forces 13 101 11 [1,2,0,8,10,9,0,4,0,7,5,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step349095 : Forces 13 101 14 [1,2,0,8,0,9,10,4,0,7,5,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349096 : Forces 13 101 14 [1,2,13,8,0,9,10,4,0,7,5,6] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step432180 : Forces 13 101 16 [1,2,0,8,13,9,10,4,0,7,5,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432181 : Forces 13 101 16 [1,2,15,8,13,9,10,4,0,7,5,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432182 : Forces 13 101 16 [1,2,0,8,13,9,10,4,15,7,5,6] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step403954 : Forces 13 101 15 [1,2,0,8,13,9,10,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step432180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349097 : Forces 13 101 14 [1,2,0,8,13,9,10,4,0,7,5,6] [] Required := by
  refine advance 6 8 ?_ step403954
  decide +kernel

theorem step349098 : Forces 13 101 14 [1,2,0,8,0,9,10,4,13,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step253192 : Forces 13 101 13 [1,2,0,8,0,9,10,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step349095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349096⟩, True.intro⟩, step349097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165811 : Forces 13 101 12 [1,2,0,8,0,9,10,4,0,7,5,6] [] Required := by
  refine advance 9 11 ?_ step253192
  decide +kernel

theorem step100521 : Forces 13 101 11 [1,2,0,8,0,9,10,4,0,7,5,6] [] Required := by
  refine advance 10 12 ?_ step165811
  decide +kernel

theorem step100522 : Forces 13 101 11 [1,2,0,8,0,9,0,4,10,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49898 : Forces 13 101 10 [1,2,0,8,0,9,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step100518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100519⟩, True.intro⟩, step100520⟩, True.intro⟩, step100521⟩, True.intro⟩, step100522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100523 : Forces 13 101 11 [1,2,0,8,0,0,9,4,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100524 : Forces 13 101 11 [1,2,10,8,0,0,9,4,0,7,5,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step100525 : Forces 13 101 11 [1,2,0,8,10,0,9,4,0,7,5,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step403955 : Forces 13 101 15 [1,2,0,8,0,10,9,4,0,7,5,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403956 : Forces 13 101 15 [1,2,14,8,0,10,9,4,0,7,5,6] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step432183 : Forces 13 101 16 [1,2,0,8,14,10,9,4,0,7,5,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432184 : Forces 13 101 16 [1,2,15,8,14,10,9,4,0,7,5,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432185 : Forces 13 101 16 [1,2,0,8,14,10,9,4,15,7,5,6] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step403957 : Forces 13 101 15 [1,2,0,8,14,10,9,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step432183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403958 : Forces 13 101 15 [1,2,0,8,0,10,9,4,14,7,5,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349099 : Forces 13 101 14 [1,2,0,8,0,10,9,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step403955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403956⟩, True.intro⟩, step403957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253193 : Forces 13 101 13 [1,2,0,8,0,10,9,4,0,7,5,6] [] Required := by
  refine advance 6 8 ?_ step349099
  decide +kernel

theorem step165812 : Forces 13 101 12 [1,2,0,8,0,10,9,4,0,7,5,6] [] Required := by
  refine advance 9 11 ?_ step253193
  decide +kernel

theorem step100526 : Forces 13 101 11 [1,2,0,8,0,10,9,4,0,7,5,6] [] Required := by
  refine advance 10 12 ?_ step165812
  decide +kernel

theorem step100527 : Forces 13 101 11 [1,2,0,8,0,0,9,4,10,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49899 : Forces 13 101 10 [1,2,0,8,0,0,9,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step100523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100524⟩, True.intro⟩, step100525⟩, step100526⟩, True.intro⟩, True.intro⟩, step100527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49900 : Forces 13 101 10 [1,2,0,8,0,0,0,4,9,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22104 : Forces 13 101 9 [1,2,0,8,0,0,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step49895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49896⟩, True.intro⟩, step49897⟩, step49898⟩, step49899⟩, True.intro⟩, step49900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49901 : Forces 13 101 10 [1,2,0,0,8,0,0,4,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49902 : Forces 13 101 10 [1,2,9,0,8,0,0,4,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49903 : Forces 13 101 10 [1,2,0,9,8,0,0,4,0,7,5,6] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step100528 : Forces 13 101 11 [1,2,0,0,8,9,0,4,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100529 : Forces 13 101 11 [1,2,10,0,8,9,0,4,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step100530 : Forces 13 101 11 [1,2,0,10,8,9,0,4,0,7,5,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step100531 : Forces 13 101 11 [1,2,0,0,8,9,10,4,0,7,5,6] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step100532 : Forces 13 101 11 [1,2,0,0,8,9,0,4,10,7,5,6] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step49904 : Forces 13 101 10 [1,2,0,0,8,9,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step100528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100529⟩, step100530⟩, True.intro⟩, True.intro⟩, step100531⟩, True.intro⟩, step100532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100533 : Forces 13 101 11 [1,2,0,0,8,0,9,4,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100534 : Forces 13 101 11 [1,2,10,0,8,0,9,4,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step100535 : Forces 13 101 11 [1,2,0,10,8,0,9,4,0,7,5,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step100536 : Forces 13 101 11 [1,2,0,0,8,10,9,4,0,7,5,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step100537 : Forces 13 101 11 [1,2,0,0,8,0,9,4,10,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49905 : Forces 13 101 10 [1,2,0,0,8,0,9,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step100533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100534⟩, step100535⟩, True.intro⟩, step100536⟩, True.intro⟩, True.intro⟩, step100537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49906 : Forces 13 101 10 [1,2,0,0,8,0,0,4,9,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22105 : Forces 13 101 9 [1,2,0,0,8,0,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step49901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49902⟩, step49903⟩, True.intro⟩, step49904⟩, step49905⟩, True.intro⟩, step49906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49907 : Forces 13 101 10 [1,2,0,0,0,8,0,4,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49908 : Forces 13 101 10 [1,2,9,0,0,8,0,4,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100538 : Forces 13 101 11 [1,2,0,9,0,8,0,4,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100539 : Forces 13 101 11 [1,2,10,9,0,8,0,4,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step100540 : Forces 13 101 11 [1,2,0,9,10,8,0,4,0,7,5,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step100541 : Forces 13 101 11 [1,2,0,9,0,8,10,4,0,7,5,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100542 : Forces 13 101 11 [1,2,0,9,0,8,0,4,10,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49909 : Forces 13 101 10 [1,2,0,9,0,8,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step100538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100539⟩, True.intro⟩, step100540⟩, True.intro⟩, step100541⟩, True.intro⟩, step100542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100543 : Forces 13 101 11 [1,2,0,0,9,8,0,4,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100544 : Forces 13 101 11 [1,2,10,0,9,8,0,4,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step349100 : Forces 13 101 14 [1,2,0,10,9,8,0,4,0,7,5,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349101 : Forces 13 101 14 [1,2,13,10,9,8,0,4,0,7,5,6] [] Required := by
  refine priced 5001 [(435,p 0x64c4a0992730839439c8),(217,p 0x2a4a5044839839ca)] ?_
  decide +kernel

theorem step349102 : Forces 13 101 14 [1,2,0,10,9,8,13,4,0,7,5,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step349103 : Forces 13 101 14 [1,2,0,10,9,8,0,4,13,7,5,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step253194 : Forces 13 101 13 [1,2,0,10,9,8,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step349100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349102⟩, True.intro⟩, step349103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165813 : Forces 13 101 12 [1,2,0,10,9,8,0,4,0,7,5,6] [] Required := by
  refine advance 9 11 ?_ step253194
  decide +kernel

theorem step100545 : Forces 13 101 11 [1,2,0,10,9,8,0,4,0,7,5,6] [] Required := by
  refine advance 10 12 ?_ step165813
  decide +kernel

theorem step100546 : Forces 13 101 11 [1,2,0,0,9,8,10,4,0,7,5,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step100547 : Forces 13 101 11 [1,2,0,0,9,8,0,4,10,7,5,6] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step49910 : Forces 13 101 10 [1,2,0,0,9,8,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step100543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100544⟩, step100545⟩, True.intro⟩, True.intro⟩, step100546⟩, True.intro⟩, step100547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100548 : Forces 13 101 11 [1,2,0,0,0,8,9,4,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step100549 : Forces 13 101 11 [1,2,10,0,0,8,9,4,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step403959 : Forces 13 101 15 [1,2,0,10,0,8,9,4,0,7,5,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403960 : Forces 13 101 15 [1,2,14,10,0,8,9,4,0,7,5,6] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step432186 : Forces 13 101 16 [1,2,0,10,14,8,9,4,0,7,5,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432187 : Forces 13 101 16 [1,2,15,10,14,8,9,4,0,7,5,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432188 : Forces 13 101 16 [1,2,0,10,14,8,9,4,15,7,5,6] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step403961 : Forces 13 101 15 [1,2,0,10,14,8,9,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step432186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403962 : Forces 13 101 15 [1,2,0,10,0,8,9,4,14,7,5,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step349104 : Forces 13 101 14 [1,2,0,10,0,8,9,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step403959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403960⟩, True.intro⟩, step403961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253195 : Forces 13 101 13 [1,2,0,10,0,8,9,4,0,7,5,6] [] Required := by
  refine advance 6 8 ?_ step349104
  decide +kernel

theorem step165814 : Forces 13 101 12 [1,2,0,10,0,8,9,4,0,7,5,6] [] Required := by
  refine advance 9 11 ?_ step253195
  decide +kernel

theorem step100550 : Forces 13 101 11 [1,2,0,10,0,8,9,4,0,7,5,6] [] Required := by
  refine advance 10 12 ?_ step165814
  decide +kernel

theorem step100551 : Forces 13 101 11 [1,2,0,0,10,8,9,4,0,7,5,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step100552 : Forces 13 101 11 [1,2,0,0,0,8,9,4,10,7,5,6] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step49911 : Forces 13 101 10 [1,2,0,0,0,8,9,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step100548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100549⟩, step100550⟩, step100551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49912 : Forces 13 101 10 [1,2,0,0,0,8,0,4,9,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22106 : Forces 13 101 9 [1,2,0,0,0,8,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step49907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49908⟩, step49909⟩, step49910⟩, True.intro⟩, step49911⟩, True.intro⟩, step49912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22107 : Forces 13 101 9 [1,2,0,0,0,0,8,4,0,7,5,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step22108 : Forces 13 101 9 [1,2,0,0,0,0,0,4,8,7,5,6] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step10380 : Forces 13 101 8 [1,2,0,0,0,0,0,4,0,7,5,6] [] Required := by
  refine splitGap ?_ step22102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22103⟩, step22104⟩, step22105⟩, step22106⟩, step22107⟩, True.intro⟩, step22108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4158 : Forces 13 101 7 [1,2,0,0,0,0,0,4,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step4159 : Forces 13 101 7 [1,2,6,0,0,0,0,4,0,0,0,5] [] Required := by
  refine priced 33 [(1,p 0x1965931282a9a268c41852082902),(1,p 0x196592d28269a268c41852082902),(1,p 0x196592d28269a268a41852082902),(4,p 0x6552529226962108),(3,p 0x5ca528318c)] ?_
  decide +kernel

theorem step10381 : Forces 13 101 8 [1,2,0,6,0,0,0,4,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step10382 : Forces 13 101 8 [1,2,7,6,0,0,0,4,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step10383 : Forces 13 101 8 [1,2,0,6,7,0,0,4,0,0,0,5] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step10384 : Forces 13 101 8 [1,2,0,6,0,7,0,4,0,0,0,5] [] Required := by
  refine priced 9997 [(526,p 0xcb2c98941728e622414834618830c2),(176,p 0xcb2b94941320e61e314824418820c2),(263,p 0xcb2b94941320e61a314824418820c2),(175,p 0xcb2a92941120e61a314824418820c2),(88,p 0x5ca52839ce),(263,p 0x2e5294)] ?_
  decide +kernel

theorem step10385 : Forces 13 101 8 [1,2,0,6,0,0,7,4,0,0,0,5] [] Required := by
  refine priced 10001 [(167,p 0xcb2c98940b49c9a241482c518828c2),(500,p 0xcb2c96940a49c9a241482c518828c2),(333,p 0xcb2b94940949c89e314824418820c2),(333,p 0x6595494a089a294824418820c2),(334,p 0x2e5294)] ?_
  decide +kernel

theorem step10386 : Forces 13 101 8 [1,2,0,6,0,0,0,4,7,0,0,5] [] Required := by
  refine priced 10004 [(163,p 0xcb2629231482a9a239482c518828c2),(650,p 0xcb262923148269a239482c518828c2),(163,p 0xcb262922d482699a31482c418820c2),(81,p 0xcb2529229482699a31482c418820c2),(163,p 0xcb2529229482699a314824418820c2),(243,p 0xb5ac318c)] ?_
  decide +kernel

theorem step10387 : Forces 13 101 8 [1,2,0,6,0,0,0,4,0,7,0,5] [] Required := by
  refine priced 10002 [(256,p 0xc98b51931282eaa2414834618830c2),(86,p 0xc98b51931282a9a241482c518828c2),(256,p 0xc98b51931282a9a239482c518828c2),(86,p 0xc98b51931282a8a239482c518828c2),(513,p 0xc98b51529282289a314824418820c2),(341,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step22109 : Forces 13 101 9 [1,2,0,6,0,0,0,4,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22110 : Forces 13 101 9 [1,2,8,6,0,0,0,4,0,0,7,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step22111 : Forces 13 101 9 [1,2,0,6,8,0,0,4,0,0,7,5] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step49913 : Forces 13 101 10 [1,2,0,6,0,8,0,4,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49914 : Forces 13 101 10 [1,2,9,6,0,8,0,4,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49915 : Forces 13 101 10 [1,2,0,6,9,8,0,4,0,0,7,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49916 : Forces 13 101 10 [1,2,0,6,0,8,9,4,0,0,7,5] [] Required := by
  refine priced 10002 [(476,p 0x1964c4a0524e25262241482c518828c2),(953,p 0xcaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step49917 : Forces 13 101 10 [1,2,0,6,0,8,0,4,9,0,7,5] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step100553 : Forces 13 101 11 [1,2,0,6,0,8,0,4,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100554 : Forces 13 101 11 [1,2,10,6,0,8,0,4,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100555 : Forces 13 101 11 [1,2,0,6,10,8,0,4,0,9,7,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step165815 : Forces 13 101 12 [1,2,0,6,0,8,10,4,0,9,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165816 : Forces 13 101 12 [1,2,11,6,0,8,10,4,0,9,7,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step165817 : Forces 13 101 12 [1,2,0,6,11,8,10,4,0,9,7,5] [] Required := by
  refine priced 9999 [(833,p 0xc96940a49c4a4c2c518828c2),(417,p 0x5494a04a4e24418820c2)] ?_
  decide +kernel

theorem step165818 : Forces 13 101 12 [1,2,0,6,0,8,10,4,11,9,7,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step100556 : Forces 13 101 11 [1,2,0,6,0,8,10,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step165815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165816⟩, True.intro⟩, step165817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100557 : Forces 13 101 11 [1,2,0,6,0,8,0,4,10,9,7,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49918 : Forces 13 101 10 [1,2,0,6,0,8,0,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step100553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100554⟩, True.intro⟩, step100555⟩, True.intro⟩, step100556⟩, True.intro⟩, step100557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22112 : Forces 13 101 9 [1,2,0,6,0,8,0,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step49913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49914⟩, True.intro⟩, step49915⟩, True.intro⟩, step49916⟩, True.intro⟩, step49917⟩, step49918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22113 : Forces 13 101 9 [1,2,0,6,0,0,8,4,0,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step22114 : Forces 13 101 9 [1,2,0,6,0,0,0,4,8,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step49919 : Forces 13 101 10 [1,2,0,6,0,0,0,4,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step49920 : Forces 13 101 10 [1,2,9,6,0,0,0,4,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49921 : Forces 13 101 10 [1,2,0,6,9,0,0,4,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step100558 : Forces 13 101 11 [1,2,0,6,0,9,0,4,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100559 : Forces 13 101 11 [1,2,10,6,0,9,0,4,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100560 : Forces 13 101 11 [1,2,0,6,10,9,0,4,0,8,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step165819 : Forces 13 101 12 [1,2,0,6,0,9,10,4,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165820 : Forces 13 101 12 [1,2,11,6,0,9,10,4,0,8,7,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step165821 : Forces 13 101 12 [1,2,0,6,11,9,10,4,0,8,7,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step165822 : Forces 13 101 12 [1,2,0,6,0,9,10,4,11,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step100561 : Forces 13 101 11 [1,2,0,6,0,9,10,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step165819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165820⟩, True.intro⟩, step165821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100562 : Forces 13 101 11 [1,2,0,6,0,9,0,4,10,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49922 : Forces 13 101 10 [1,2,0,6,0,9,0,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step100558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100559⟩, True.intro⟩, step100560⟩, True.intro⟩, step100561⟩, True.intro⟩, step100562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100563 : Forces 13 101 11 [1,2,0,6,0,0,9,4,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100564 : Forces 13 101 11 [1,2,10,6,0,0,9,4,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100565 : Forces 13 101 11 [1,2,0,6,10,0,9,4,0,8,7,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step165823 : Forces 13 101 12 [1,2,0,6,0,10,9,4,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165824 : Forces 13 101 12 [1,2,11,6,0,10,9,4,0,8,7,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step165825 : Forces 13 101 12 [1,2,0,6,11,10,9,4,0,8,7,5] [] Required := by
  refine priced 9996 [(345,p 0xc98940a49c4a4c34518828c2),(345,p 0x64b4a0524e34518828c2),(344,p 0x64b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step165826 : Forces 13 101 12 [1,2,0,6,0,10,9,4,11,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step100566 : Forces 13 101 11 [1,2,0,6,0,10,9,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step165823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165824⟩, True.intro⟩, step165825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100567 : Forces 13 101 11 [1,2,0,6,0,0,9,4,10,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49923 : Forces 13 101 10 [1,2,0,6,0,0,9,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step100563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100564⟩, True.intro⟩, step100565⟩, step100566⟩, True.intro⟩, True.intro⟩, step100567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49924 : Forces 13 101 10 [1,2,0,6,0,0,0,4,9,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22115 : Forces 13 101 9 [1,2,0,6,0,0,0,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step49919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49920⟩, True.intro⟩, step49921⟩, step49922⟩, step49923⟩, True.intro⟩, step49924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10388 : Forces 13 101 8 [1,2,0,6,0,0,0,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step22109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22110⟩, True.intro⟩, step22111⟩, step22112⟩, step22113⟩, True.intro⟩, step22114⟩, step22115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4160 : Forces 13 101 7 [1,2,0,6,0,0,0,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step10381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10382⟩, True.intro⟩, step10383⟩, step10384⟩, step10385⟩, True.intro⟩, step10386⟩, step10387⟩, step10388⟩, True.intro⟩
  decide +kernel

end Pure13L101
