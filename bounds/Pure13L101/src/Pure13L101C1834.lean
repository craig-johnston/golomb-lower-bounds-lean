import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45459 : Forces 13 101 9 [2,1,0,0,0,6,0,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45460 : Forces 13 101 9 [2,1,8,0,0,6,0,7,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156901 : Forces 13 101 11 [2,1,0,8,0,6,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156902 : Forces 13 101 11 [2,1,10,8,0,6,0,7,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step238974 : Forces 13 101 12 [2,1,0,8,10,6,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238975 : Forces 13 101 12 [2,1,11,8,10,6,0,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step238976 : Forces 13 101 12 [2,1,0,8,10,6,11,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step238977 : Forces 13 101 12 [2,1,0,8,10,6,0,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step238978 : Forces 13 101 12 [2,1,0,8,10,6,0,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156903 : Forces 13 101 11 [2,1,0,8,10,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238976⟩, True.intro⟩, step238977⟩, step238978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238979 : Forces 13 101 12 [2,1,0,8,0,6,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step238980 : Forces 13 101 12 [2,1,11,8,0,6,10,7,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step238981 : Forces 13 101 12 [2,1,0,8,11,6,10,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step334371 : Forces 13 101 13 [2,1,0,8,0,6,10,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334372 : Forces 13 101 13 [2,1,12,8,0,6,10,7,11,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step334373 : Forces 13 101 13 [2,1,0,8,12,6,10,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334374 : Forces 13 101 13 [2,1,0,8,0,6,10,7,11,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step238982 : Forces 13 101 12 [2,1,0,8,0,6,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step334371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334372⟩, True.intro⟩, step334373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238983 : Forces 13 101 12 [2,1,0,8,0,6,10,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156904 : Forces 13 101 11 [2,1,0,8,0,6,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238980⟩, True.intro⟩, step238981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238982⟩, step238983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238984 : Forces 13 101 12 [2,1,0,8,0,6,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238985 : Forces 13 101 12 [2,1,11,8,0,6,0,7,10,0,5,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step238986 : Forces 13 101 12 [2,1,0,8,11,6,0,7,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step238987 : Forces 13 101 12 [2,1,0,8,0,6,11,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step334375 : Forces 13 101 13 [2,1,0,8,0,6,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step334376 : Forces 13 101 13 [2,1,12,8,0,6,0,7,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step334377 : Forces 13 101 13 [2,1,0,8,12,6,0,7,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step334378 : Forces 13 101 13 [2,1,0,8,0,6,12,7,10,11,5,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step238988 : Forces 13 101 12 [2,1,0,8,0,6,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step334375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334376⟩, True.intro⟩, step334377⟩, True.intro⟩, step334378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156905 : Forces 13 101 11 [2,1,0,8,0,6,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step238984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238985⟩, True.intro⟩, step238986⟩, True.intro⟩, step238987⟩, True.intro⟩, True.intro⟩, step238988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238989 : Forces 13 101 12 [2,1,0,8,0,6,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step238990 : Forces 13 101 12 [2,1,11,8,0,6,0,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step238991 : Forces 13 101 12 [2,1,0,8,11,6,0,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334379 : Forces 13 101 13 [2,1,0,8,0,6,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334380 : Forces 13 101 13 [2,1,12,8,0,6,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334381 : Forces 13 101 13 [2,1,0,8,12,6,11,7,0,10,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334382 : Forces 13 101 13 [2,1,0,8,0,6,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step238992 : Forces 13 101 12 [2,1,0,8,0,6,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step334379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334380⟩, True.intro⟩, step334381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334383 : Forces 13 101 13 [2,1,0,8,0,6,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step334384 : Forces 13 101 13 [2,1,12,8,0,6,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334385 : Forces 13 101 13 [2,1,0,8,12,6,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step334386 : Forces 13 101 13 [2,1,0,8,0,6,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238993 : Forces 13 101 12 [2,1,0,8,0,6,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step334383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334384⟩, True.intro⟩, step334385⟩, True.intro⟩, step334386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156906 : Forces 13 101 11 [2,1,0,8,0,6,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step238989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238990⟩, True.intro⟩, step238991⟩, True.intro⟩, step238992⟩, True.intro⟩, step238993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93666 : Forces 13 101 10 [2,1,0,8,0,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156902⟩, True.intro⟩, step156903⟩, True.intro⟩, step156904⟩, True.intro⟩, step156905⟩, step156906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45461 : Forces 13 101 9 [2,1,0,8,0,6,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93666
  decide +kernel

theorem step156907 : Forces 13 101 11 [2,1,0,0,8,6,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156908 : Forces 13 101 11 [2,1,10,0,8,6,0,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step238994 : Forces 13 101 12 [2,1,0,10,8,6,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238995 : Forces 13 101 12 [2,1,11,10,8,6,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238996 : Forces 13 101 12 [2,1,0,10,8,6,11,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step238997 : Forces 13 101 12 [2,1,0,10,8,6,0,7,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334387 : Forces 13 101 13 [2,1,0,10,8,6,0,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334388 : Forces 13 101 13 [2,1,12,10,8,6,0,7,0,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step334389 : Forces 13 101 13 [2,1,0,10,8,6,12,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step396566 : Forces 13 101 14 [2,1,0,10,8,6,0,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396567 : Forces 13 101 14 [2,1,13,10,8,6,0,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396568 : Forces 13 101 14 [2,1,0,10,8,6,13,7,12,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step334390 : Forces 13 101 13 [2,1,0,10,8,6,0,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step396566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238998 : Forces 13 101 12 [2,1,0,10,8,6,0,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step334387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334389⟩, True.intro⟩, step334390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156909 : Forces 13 101 11 [2,1,0,10,8,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238996⟩, True.intro⟩, step238997⟩, step238998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238999 : Forces 13 101 12 [2,1,0,0,8,6,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239000 : Forces 13 101 12 [2,1,11,0,8,6,10,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334391 : Forces 13 101 13 [2,1,0,11,8,6,10,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334392 : Forces 13 101 13 [2,1,12,11,8,6,10,7,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step334393 : Forces 13 101 13 [2,1,0,11,8,6,10,7,12,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334394 : Forces 13 101 13 [2,1,0,11,8,6,10,7,0,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239001 : Forces 13 101 12 [2,1,0,11,8,6,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step334391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334393⟩, step334394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334395 : Forces 13 101 13 [2,1,0,0,8,6,10,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334396 : Forces 13 101 13 [2,1,12,0,8,6,10,7,11,0,5,4] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step334397 : Forces 13 101 13 [2,1,0,12,8,6,10,7,11,0,5,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step334398 : Forces 13 101 13 [2,1,0,0,8,6,10,7,11,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239002 : Forces 13 101 12 [2,1,0,0,8,6,10,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step334395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334396⟩, step334397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239003 : Forces 13 101 12 [2,1,0,0,8,6,10,7,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156910 : Forces 13 101 11 [2,1,0,0,8,6,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239000⟩, step239001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239002⟩, step239003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239004 : Forces 13 101 12 [2,1,0,0,8,6,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239005 : Forces 13 101 12 [2,1,11,0,8,6,0,7,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334399 : Forces 13 101 13 [2,1,0,11,8,6,0,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334400 : Forces 13 101 13 [2,1,12,11,8,6,0,7,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step334401 : Forces 13 101 13 [2,1,0,11,8,6,12,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step334402 : Forces 13 101 13 [2,1,0,11,8,6,0,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239006 : Forces 13 101 12 [2,1,0,11,8,6,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step334399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334401⟩, True.intro⟩, True.intro⟩, step334402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239007 : Forces 13 101 12 [2,1,0,0,8,6,11,7,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step334403 : Forces 13 101 13 [2,1,0,0,8,6,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334404 : Forces 13 101 13 [2,1,12,0,8,6,0,7,10,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step334405 : Forces 13 101 13 [2,1,0,12,8,6,0,7,10,11,5,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step334406 : Forces 13 101 13 [2,1,0,0,8,6,12,7,10,11,5,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step239008 : Forces 13 101 12 [2,1,0,0,8,6,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step334403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334404⟩, step334405⟩, True.intro⟩, True.intro⟩, step334406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156911 : Forces 13 101 11 [2,1,0,0,8,6,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step239004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239005⟩, step239006⟩, True.intro⟩, True.intro⟩, step239007⟩, True.intro⟩, True.intro⟩, step239008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239009 : Forces 13 101 12 [2,1,0,0,8,6,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step239010 : Forces 13 101 12 [2,1,11,0,8,6,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step239011 : Forces 13 101 12 [2,1,0,11,8,6,0,7,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334407 : Forces 13 101 13 [2,1,0,0,8,6,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step334408 : Forces 13 101 13 [2,1,12,0,8,6,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step396569 : Forces 13 101 14 [2,1,0,12,8,6,11,7,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396570 : Forces 13 101 14 [2,1,13,12,8,6,11,7,0,10,5,4] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step396571 : Forces 13 101 14 [2,1,0,12,8,6,11,7,13,10,5,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step334409 : Forces 13 101 13 [2,1,0,12,8,6,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step396569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334410 : Forces 13 101 13 [2,1,0,0,8,6,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step239012 : Forces 13 101 12 [2,1,0,0,8,6,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step334407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334408⟩, step334409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334411 : Forces 13 101 13 [2,1,0,0,8,6,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334412 : Forces 13 101 13 [2,1,12,0,8,6,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334413 : Forces 13 101 13 [2,1,0,12,8,6,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step334414 : Forces 13 101 13 [2,1,0,0,8,6,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step239013 : Forces 13 101 12 [2,1,0,0,8,6,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step334411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334412⟩, step334413⟩, True.intro⟩, True.intro⟩, step334414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156912 : Forces 13 101 11 [2,1,0,0,8,6,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step239009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239010⟩, step239011⟩, True.intro⟩, True.intro⟩, step239012⟩, True.intro⟩, step239013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93667 : Forces 13 101 10 [2,1,0,0,8,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156908⟩, step156909⟩, True.intro⟩, True.intro⟩, step156910⟩, True.intro⟩, step156911⟩, step156912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45462 : Forces 13 101 9 [2,1,0,0,8,6,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93667
  decide +kernel

theorem step156913 : Forces 13 101 11 [2,1,0,0,0,6,8,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step156914 : Forces 13 101 11 [2,1,10,0,0,6,8,7,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x32992940949c6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step239014 : Forces 13 101 12 [2,1,0,10,0,6,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239015 : Forces 13 101 12 [2,1,11,10,0,6,8,7,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step239016 : Forces 13 101 12 [2,1,0,10,11,6,8,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step334415 : Forces 13 101 13 [2,1,0,10,0,6,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334416 : Forces 13 101 13 [2,1,12,10,0,6,8,7,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step334417 : Forces 13 101 13 [2,1,0,10,12,6,8,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334418 : Forces 13 101 13 [2,1,0,10,0,6,8,7,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239017 : Forces 13 101 12 [2,1,0,10,0,6,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step334415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334416⟩, True.intro⟩, step334417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334419 : Forces 13 101 13 [2,1,0,10,0,6,8,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step334420 : Forces 13 101 13 [2,1,12,10,0,6,8,7,0,11,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step396572 : Forces 13 101 14 [2,1,0,10,12,6,8,7,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396573 : Forces 13 101 14 [2,1,13,10,12,6,8,7,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396574 : Forces 13 101 14 [2,1,0,10,12,6,8,7,13,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step334421 : Forces 13 101 13 [2,1,0,10,12,6,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step396572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334422 : Forces 13 101 13 [2,1,0,10,0,6,8,7,12,11,5,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step239018 : Forces 13 101 12 [2,1,0,10,0,6,8,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step334419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334420⟩, True.intro⟩, step334421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156915 : Forces 13 101 11 [2,1,0,10,0,6,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239015⟩, True.intro⟩, step239016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239017⟩, step239018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239019 : Forces 13 101 12 [2,1,0,0,10,6,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239020 : Forces 13 101 12 [2,1,11,0,10,6,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step239021 : Forces 13 101 12 [2,1,0,11,10,6,8,7,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step334423 : Forces 13 101 13 [2,1,0,0,10,6,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334424 : Forces 13 101 13 [2,1,12,0,10,6,8,7,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step334425 : Forces 13 101 13 [2,1,0,12,10,6,8,7,11,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step334426 : Forces 13 101 13 [2,1,0,0,10,6,8,7,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239022 : Forces 13 101 12 [2,1,0,0,10,6,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step334423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334424⟩, step334425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239023 : Forces 13 101 12 [2,1,0,0,10,6,8,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156916 : Forces 13 101 11 [2,1,0,0,10,6,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step239019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239020⟩, step239021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239022⟩, step239023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239024 : Forces 13 101 12 [2,1,0,0,0,6,8,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239025 : Forces 13 101 12 [2,1,11,0,0,6,8,7,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334427 : Forces 13 101 13 [2,1,0,11,0,6,8,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334428 : Forces 13 101 13 [2,1,12,11,0,6,8,7,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step396575 : Forces 13 101 14 [2,1,0,11,12,6,8,7,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396576 : Forces 13 101 14 [2,1,13,11,12,6,8,7,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step396577 : Forces 13 101 14 [2,1,0,11,12,6,8,7,10,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step334429 : Forces 13 101 13 [2,1,0,11,12,6,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step396575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334430 : Forces 13 101 13 [2,1,0,11,0,6,8,7,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239026 : Forces 13 101 12 [2,1,0,11,0,6,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step334427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334428⟩, True.intro⟩, step334429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239027 : Forces 13 101 12 [2,1,0,0,11,6,8,7,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step239028 : Forces 13 101 12 [2,1,0,0,0,6,8,7,10,11,5,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step156917 : Forces 13 101 11 [2,1,0,0,0,6,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step239024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239025⟩, step239026⟩, step239027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156918 : Forces 13 101 11 [2,1,0,0,0,6,8,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93668 : Forces 13 101 10 [2,1,0,0,0,6,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156914⟩, step156915⟩, step156916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156917⟩, step156918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45463 : Forces 13 101 9 [2,1,0,0,0,6,8,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93668
  decide +kernel

theorem step156919 : Forces 13 101 11 [2,1,0,0,0,6,0,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step156920 : Forces 13 101 11 [2,1,10,0,0,6,0,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step239029 : Forces 13 101 12 [2,1,0,10,0,6,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step396578 : Forces 13 101 14 [2,1,11,10,0,6,0,7,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step396579 : Forces 13 101 14 [2,1,11,10,13,6,0,7,8,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step396580 : Forces 13 101 14 [2,1,11,10,0,6,13,7,8,0,5,4] [] Required := by
  refine priced 4 [(1,p 0x1929491a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step396581 : Forces 13 101 14 [2,1,11,10,0,6,0,7,8,13,5,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step334431 : Forces 13 101 13 [2,1,11,10,0,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step396578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396579⟩, True.intro⟩, step396580⟩, True.intro⟩, True.intro⟩, step396581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239030 : Forces 13 101 12 [2,1,11,10,0,6,0,7,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334431
  decide +kernel

theorem step334432 : Forces 13 101 13 [2,1,0,10,11,6,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334433 : Forces 13 101 13 [2,1,12,10,11,6,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334434 : Forces 13 101 13 [2,1,0,10,11,6,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334435 : Forces 13 101 13 [2,1,0,10,11,6,0,7,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239031 : Forces 13 101 12 [2,1,0,10,11,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334434⟩, True.intro⟩, True.intro⟩, step334435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334436 : Forces 13 101 13 [2,1,0,10,0,6,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334437 : Forces 13 101 13 [2,1,12,10,0,6,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334438 : Forces 13 101 13 [2,1,0,10,12,6,11,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334439 : Forces 13 101 13 [2,1,0,10,0,6,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239032 : Forces 13 101 12 [2,1,0,10,0,6,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334437⟩, True.intro⟩, step334438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239033 : Forces 13 101 12 [2,1,0,10,0,6,0,7,8,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156921 : Forces 13 101 11 [2,1,0,10,0,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step239029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239030⟩, True.intro⟩, step239031⟩, True.intro⟩, step239032⟩, True.intro⟩, True.intro⟩, step239033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239034 : Forces 13 101 12 [2,1,0,0,10,6,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239035 : Forces 13 101 12 [2,1,11,0,10,6,0,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step334440 : Forces 13 101 13 [2,1,0,11,10,6,0,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334441 : Forces 13 101 13 [2,1,12,11,10,6,0,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334442 : Forces 13 101 13 [2,1,0,11,10,6,12,7,8,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334443 : Forces 13 101 13 [2,1,0,11,10,6,0,7,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239036 : Forces 13 101 12 [2,1,0,11,10,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334442⟩, True.intro⟩, True.intro⟩, step334443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334444 : Forces 13 101 13 [2,1,0,0,10,6,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334445 : Forces 13 101 13 [2,1,12,0,10,6,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334446 : Forces 13 101 13 [2,1,0,12,10,6,11,7,8,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step334447 : Forces 13 101 13 [2,1,0,0,10,6,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239037 : Forces 13 101 12 [2,1,0,0,10,6,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334445⟩, step334446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239038 : Forces 13 101 12 [2,1,0,0,10,6,0,7,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156922 : Forces 13 101 11 [2,1,0,0,10,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step239034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239035⟩, step239036⟩, True.intro⟩, True.intro⟩, step239037⟩, True.intro⟩, True.intro⟩, step239038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239039 : Forces 13 101 12 [2,1,0,0,0,6,10,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239040 : Forces 13 101 12 [2,1,11,0,0,6,10,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step334448 : Forces 13 101 13 [2,1,0,11,0,6,10,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334449 : Forces 13 101 13 [2,1,12,11,0,6,10,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334450 : Forces 13 101 13 [2,1,0,11,12,6,10,7,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step334451 : Forces 13 101 13 [2,1,0,11,0,6,10,7,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239041 : Forces 13 101 12 [2,1,0,11,0,6,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334449⟩, True.intro⟩, step334450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239042 : Forces 13 101 12 [2,1,0,0,11,6,10,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step239043 : Forces 13 101 12 [2,1,0,0,0,6,10,7,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156923 : Forces 13 101 11 [2,1,0,0,0,6,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step239039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239040⟩, step239041⟩, step239042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156924 : Forces 13 101 11 [2,1,0,0,0,6,0,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93669 : Forces 13 101 10 [2,1,0,0,0,6,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step156919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156920⟩, step156921⟩, step156922⟩, True.intro⟩, step156923⟩, True.intro⟩, True.intro⟩, step156924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45464 : Forces 13 101 9 [2,1,0,0,0,6,0,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93669
  decide +kernel

theorem step156925 : Forces 13 101 11 [2,1,0,0,0,6,0,7,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step156926 : Forces 13 101 11 [2,1,10,0,0,6,0,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step239044 : Forces 13 101 12 [2,1,0,10,0,6,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239045 : Forces 13 101 12 [2,1,11,10,0,6,0,7,0,8,5,4] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step239046 : Forces 13 101 12 [2,1,0,10,11,6,0,7,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step239047 : Forces 13 101 12 [2,1,0,10,0,6,11,7,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step239048 : Forces 13 101 12 [2,1,0,10,0,6,0,7,11,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step156927 : Forces 13 101 11 [2,1,0,10,0,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step239044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239045⟩, True.intro⟩, step239046⟩, True.intro⟩, step239047⟩, True.intro⟩, step239048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239049 : Forces 13 101 12 [2,1,0,0,10,6,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step239050 : Forces 13 101 12 [2,1,11,0,10,6,0,7,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step334452 : Forces 13 101 13 [2,1,0,11,10,6,0,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334453 : Forces 13 101 13 [2,1,12,11,10,6,0,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429328 : Forces 13 101 15 [2,1,0,11,10,6,12,7,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429329 : Forces 13 101 15 [2,1,14,11,10,6,12,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429330 : Forces 13 101 15 [2,1,0,11,10,6,12,7,14,8,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step396582 : Forces 13 101 14 [2,1,0,11,10,6,12,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step429328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334454 : Forces 13 101 13 [2,1,0,11,10,6,12,7,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396582
  decide +kernel

theorem step334455 : Forces 13 101 13 [2,1,0,11,10,6,0,7,12,8,5,4] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step239051 : Forces 13 101 12 [2,1,0,11,10,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step334452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334454⟩, True.intro⟩, step334455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239052 : Forces 13 101 12 [2,1,0,0,10,6,11,7,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step239053 : Forces 13 101 12 [2,1,0,0,10,6,0,7,11,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step156928 : Forces 13 101 11 [2,1,0,0,10,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step239049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239050⟩, step239051⟩, True.intro⟩, True.intro⟩, step239052⟩, True.intro⟩, step239053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156929 : Forces 13 101 11 [2,1,0,0,0,6,10,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156930 : Forces 13 101 11 [2,1,0,0,0,6,0,7,10,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93670 : Forces 13 101 10 [2,1,0,0,0,6,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step156925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156926⟩, step156927⟩, step156928⟩, True.intro⟩, step156929⟩, True.intro⟩, step156930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45465 : Forces 13 101 9 [2,1,0,0,0,6,0,7,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93670
  decide +kernel

theorem step20053 : Forces 13 101 8 [2,1,0,0,0,6,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step45459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45460⟩, step45461⟩, step45462⟩, True.intro⟩, step45463⟩, True.intro⟩, step45464⟩, step45465⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
