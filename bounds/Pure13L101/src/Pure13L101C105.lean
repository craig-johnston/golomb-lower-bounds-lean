import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23355 : Forces 13 101 9 [1,2,0,0,5,7,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step23356 : Forces 13 101 9 [1,2,8,0,5,7,0,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step23357 : Forces 13 101 9 [1,2,0,8,5,7,0,0,0,0,6,4] [] Required := by
  refine priced 10001 [(455,p 0x32cb2992730839439c834618830c2),(454,p 0x32caa990730839439c834518828c2),(455,p 0x2e9a239ce),(1818,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step52182 : Forces 13 101 10 [1,2,0,0,5,7,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step52183 : Forces 13 101 10 [1,2,9,0,5,7,8,0,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52184 : Forces 13 101 10 [1,2,0,9,5,7,8,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step168978 : Forces 13 101 12 [1,2,0,0,5,7,8,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step168979 : Forces 13 101 12 [1,2,11,0,5,7,8,9,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step168980 : Forces 13 101 12 [1,2,0,11,5,7,8,9,0,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step168981 : Forces 13 101 12 [1,2,0,0,5,7,8,9,11,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step168982 : Forces 13 101 12 [1,2,0,0,5,7,8,9,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103197 : Forces 13 101 11 [1,2,0,0,5,7,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step168978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168979⟩, step168980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168981⟩, step168982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52185 : Forces 13 101 10 [1,2,0,0,5,7,8,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103197
  decide +kernel

theorem step168983 : Forces 13 101 12 [1,2,0,0,5,7,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step168984 : Forces 13 101 12 [1,2,11,0,5,7,8,0,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step350361 : Forces 13 101 14 [1,2,0,11,5,7,8,0,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350362 : Forces 13 101 14 [1,2,13,11,5,7,8,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step350363 : Forces 13 101 14 [1,2,0,11,5,7,8,13,9,0,6,4] [] Required := by
  refine priced 9996 [(625,p 0xc98a48c520528e34618830c2),(208,p 0x64c5245a9034618830c2)] ?_
  decide +kernel

theorem step350364 : Forces 13 101 14 [1,2,0,11,5,7,8,0,9,13,6,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step256501 : Forces 13 101 13 [1,2,0,11,5,7,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step350361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350363⟩, True.intro⟩, step350364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168985 : Forces 13 101 12 [1,2,0,11,5,7,8,0,9,0,6,4] [] Required := by
  refine advance 4 6 ?_ step256501
  decide +kernel

theorem step168986 : Forces 13 101 12 [1,2,0,0,5,7,8,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step168987 : Forces 13 101 12 [1,2,0,0,5,7,8,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step103198 : Forces 13 101 11 [1,2,0,0,5,7,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step168983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168984⟩, step168985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168986⟩, True.intro⟩, step168987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52186 : Forces 13 101 10 [1,2,0,0,5,7,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103198
  decide +kernel

theorem step52187 : Forces 13 101 10 [1,2,0,0,5,7,8,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step23358 : Forces 13 101 9 [1,2,0,0,5,7,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52183⟩, step52184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52185⟩, step52186⟩, step52187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52188 : Forces 13 101 10 [1,2,0,0,5,7,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52189 : Forces 13 101 10 [1,2,9,0,5,7,0,8,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52190 : Forces 13 101 10 [1,2,0,9,5,7,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step168988 : Forces 13 101 12 [1,2,0,0,5,7,9,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step168989 : Forces 13 101 12 [1,2,11,0,5,7,9,8,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step168990 : Forces 13 101 12 [1,2,0,11,5,7,9,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step350365 : Forces 13 101 14 [1,2,0,0,5,7,9,8,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step350366 : Forces 13 101 14 [1,2,13,0,5,7,9,8,11,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step350367 : Forces 13 101 14 [1,2,0,13,5,7,9,8,11,0,6,4] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step350368 : Forces 13 101 14 [1,2,0,0,5,7,9,8,11,13,6,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step256502 : Forces 13 101 13 [1,2,0,0,5,7,9,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step350365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350366⟩, step350367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168991 : Forces 13 101 12 [1,2,0,0,5,7,9,8,11,0,6,4] [] Required := by
  refine advance 4 6 ?_ step256502
  decide +kernel

theorem step168992 : Forces 13 101 12 [1,2,0,0,5,7,9,8,0,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103199 : Forces 13 101 11 [1,2,0,0,5,7,9,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step168988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168989⟩, step168990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168991⟩, step168992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52191 : Forces 13 101 10 [1,2,0,0,5,7,9,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103199
  decide +kernel

theorem step168993 : Forces 13 101 12 [1,2,0,0,5,7,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168994 : Forces 13 101 12 [1,2,11,0,5,7,0,8,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step168995 : Forces 13 101 12 [1,2,0,11,5,7,0,8,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step350369 : Forces 13 101 14 [1,2,0,0,5,7,11,8,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step404545 : Forces 13 101 15 [1,2,13,0,5,7,11,8,9,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step404546 : Forces 13 101 15 [1,2,13,14,5,7,11,8,9,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step404547 : Forces 13 101 15 [1,2,13,0,5,7,11,8,9,14,6,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step350370 : Forces 13 101 14 [1,2,13,0,5,7,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step404545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350371 : Forces 13 101 14 [1,2,0,13,5,7,11,8,9,0,6,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step350372 : Forces 13 101 14 [1,2,0,0,5,7,11,8,9,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step256503 : Forces 13 101 13 [1,2,0,0,5,7,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step350369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350370⟩, step350371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168996 : Forces 13 101 12 [1,2,0,0,5,7,11,8,9,0,6,4] [] Required := by
  refine advance 4 6 ?_ step256503
  decide +kernel

theorem step168997 : Forces 13 101 12 [1,2,0,0,5,7,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103200 : Forces 13 101 11 [1,2,0,0,5,7,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step168993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168994⟩, step168995⟩, True.intro⟩, True.intro⟩, step168996⟩, True.intro⟩, True.intro⟩, step168997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52192 : Forces 13 101 10 [1,2,0,0,5,7,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103200
  decide +kernel

theorem step168998 : Forces 13 101 12 [1,2,0,0,5,7,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step168999 : Forces 13 101 12 [1,2,11,0,5,7,0,8,0,9,6,4] [] Required := by
  refine priced 10 [(1,p 0x64a4a0990730839468c41852082902),(3,p 0x94a439ce)] ?_
  decide +kernel

theorem step350373 : Forces 13 101 14 [1,2,0,11,5,7,0,8,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350374 : Forces 13 101 14 [1,2,13,11,5,7,0,8,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step404548 : Forces 13 101 15 [1,2,0,11,5,7,13,8,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404549 : Forces 13 101 15 [1,2,14,11,5,7,13,8,0,9,6,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step404550 : Forces 13 101 15 [1,2,0,11,5,7,13,8,14,9,6,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step350375 : Forces 13 101 14 [1,2,0,11,5,7,13,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step404548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404551 : Forces 13 101 15 [1,2,0,11,5,7,0,8,13,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404552 : Forces 13 101 15 [1,2,14,11,5,7,0,8,13,9,6,4] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step404553 : Forces 13 101 15 [1,2,0,11,5,7,14,8,13,9,6,4] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step350376 : Forces 13 101 14 [1,2,0,11,5,7,0,8,13,9,6,4] [] Required := by
  refine splitGap ?_ step404551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256504 : Forces 13 101 13 [1,2,0,11,5,7,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step350373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350375⟩, True.intro⟩, step350376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169000 : Forces 13 101 12 [1,2,0,11,5,7,0,8,0,9,6,4] [] Required := by
  refine advance 4 6 ?_ step256504
  decide +kernel

theorem step169001 : Forces 13 101 12 [1,2,0,0,5,7,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169002 : Forces 13 101 12 [1,2,0,0,5,7,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103201 : Forces 13 101 11 [1,2,0,0,5,7,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step168998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168999⟩, step169000⟩, True.intro⟩, True.intro⟩, step169001⟩, True.intro⟩, step169002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52193 : Forces 13 101 10 [1,2,0,0,5,7,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103201
  decide +kernel

theorem step23359 : Forces 13 101 9 [1,2,0,0,5,7,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step52188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52189⟩, step52190⟩, True.intro⟩, True.intro⟩, step52191⟩, True.intro⟩, step52192⟩, step52193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52194 : Forces 13 101 10 [1,2,0,0,5,7,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52195 : Forces 13 101 10 [1,2,9,0,5,7,0,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52196 : Forces 13 101 10 [1,2,0,9,5,7,0,0,8,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step169003 : Forces 13 101 12 [1,2,0,0,5,7,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169004 : Forces 13 101 12 [1,2,11,0,5,7,9,0,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step169005 : Forces 13 101 12 [1,2,0,11,5,7,9,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step350377 : Forces 13 101 14 [1,2,0,0,5,7,9,11,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step350378 : Forces 13 101 14 [1,2,13,0,5,7,9,11,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step350379 : Forces 13 101 14 [1,2,0,13,5,7,9,11,8,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step350380 : Forces 13 101 14 [1,2,0,0,5,7,9,11,8,13,6,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step256505 : Forces 13 101 13 [1,2,0,0,5,7,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step350377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350378⟩, step350379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169006 : Forces 13 101 12 [1,2,0,0,5,7,9,11,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step256505
  decide +kernel

theorem step169007 : Forces 13 101 12 [1,2,0,0,5,7,9,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103202 : Forces 13 101 11 [1,2,0,0,5,7,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169004⟩, step169005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169006⟩, True.intro⟩, step169007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52197 : Forces 13 101 10 [1,2,0,0,5,7,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103202
  decide +kernel

theorem step169008 : Forces 13 101 12 [1,2,0,0,5,7,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169009 : Forces 13 101 12 [1,2,11,0,5,7,0,9,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step169010 : Forces 13 101 12 [1,2,0,11,5,7,0,9,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step350381 : Forces 13 101 14 [1,2,0,0,5,7,11,9,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step404554 : Forces 13 101 15 [1,2,13,0,5,7,11,9,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step404555 : Forces 13 101 15 [1,2,13,14,5,7,11,9,8,0,6,4] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step404556 : Forces 13 101 15 [1,2,13,0,5,7,11,9,8,14,6,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step350382 : Forces 13 101 14 [1,2,13,0,5,7,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step404554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350383 : Forces 13 101 14 [1,2,0,13,5,7,11,9,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step350384 : Forces 13 101 14 [1,2,0,0,5,7,11,9,8,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step256506 : Forces 13 101 13 [1,2,0,0,5,7,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step350381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350382⟩, step350383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169011 : Forces 13 101 12 [1,2,0,0,5,7,11,9,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step256506
  decide +kernel

theorem step169012 : Forces 13 101 12 [1,2,0,0,5,7,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103203 : Forces 13 101 11 [1,2,0,0,5,7,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169009⟩, step169010⟩, True.intro⟩, True.intro⟩, step169011⟩, True.intro⟩, True.intro⟩, step169012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52198 : Forces 13 101 10 [1,2,0,0,5,7,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103203
  decide +kernel

theorem step169013 : Forces 13 101 12 [1,2,0,0,5,7,0,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step169014 : Forces 13 101 12 [1,2,11,0,5,7,0,0,8,9,6,4] [] Required := by
  refine priced 10000 [(625,p 0x32992730939478c41862083102),(1250,p 0x133c73982108),(625,p 0x113c73982108)] ?_
  decide +kernel

theorem step169015 : Forces 13 101 12 [1,2,0,11,5,7,0,0,8,9,6,4] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step169016 : Forces 13 101 12 [1,2,0,0,5,7,11,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169017 : Forces 13 101 12 [1,2,0,0,5,7,0,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103204 : Forces 13 101 11 [1,2,0,0,5,7,0,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169014⟩, step169015⟩, True.intro⟩, True.intro⟩, step169016⟩, step169017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52199 : Forces 13 101 10 [1,2,0,0,5,7,0,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103204
  decide +kernel

theorem step23360 : Forces 13 101 9 [1,2,0,0,5,7,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step52194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52195⟩, step52196⟩, True.intro⟩, True.intro⟩, step52197⟩, step52198⟩, True.intro⟩, step52199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52200 : Forces 13 101 10 [1,2,0,0,5,7,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step52201 : Forces 13 101 10 [1,2,9,0,5,7,0,0,0,8,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52202 : Forces 13 101 10 [1,2,0,9,5,7,0,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step52203 : Forces 13 101 10 [1,2,0,0,5,7,9,0,0,8,6,4] [] Required := by
  refine priced 9 [(1,p 0x5d3210710830d1c318818c2),(1,p 0x2a990838d1c318818c2),(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step169018 : Forces 13 101 12 [1,2,0,0,5,7,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step169019 : Forces 13 101 12 [1,2,11,0,5,7,0,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350385 : Forces 13 101 14 [1,2,0,11,5,7,0,9,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350386 : Forces 13 101 14 [1,2,13,11,5,7,0,9,0,8,6,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step432466 : Forces 13 101 16 [1,2,0,11,5,7,13,9,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432467 : Forces 13 101 16 [1,2,15,11,5,7,13,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432468 : Forces 13 101 16 [1,2,0,11,5,7,13,9,15,8,6,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step404557 : Forces 13 101 15 [1,2,0,11,5,7,13,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step432466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350387 : Forces 13 101 14 [1,2,0,11,5,7,13,9,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404557
  decide +kernel

theorem step432469 : Forces 13 101 16 [1,2,0,11,5,7,0,9,13,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432470 : Forces 13 101 16 [1,2,15,11,5,7,0,9,13,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432471 : Forces 13 101 16 [1,2,0,11,5,7,15,9,13,8,6,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step404558 : Forces 13 101 15 [1,2,0,11,5,7,0,9,13,8,6,4] [] Required := by
  refine splitGap ?_ step432469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350388 : Forces 13 101 14 [1,2,0,11,5,7,0,9,13,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404558
  decide +kernel

theorem step256507 : Forces 13 101 13 [1,2,0,11,5,7,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step350385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350387⟩, True.intro⟩, step350388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169020 : Forces 13 101 12 [1,2,0,11,5,7,0,9,0,8,6,4] [] Required := by
  refine advance 4 6 ?_ step256507
  decide +kernel

theorem step169021 : Forces 13 101 12 [1,2,0,0,5,7,11,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step350389 : Forces 13 101 14 [1,2,0,0,5,7,0,9,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step350390 : Forces 13 101 14 [1,2,13,0,5,7,0,9,11,8,6,4] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step350391 : Forces 13 101 14 [1,2,0,13,5,7,0,9,11,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step350392 : Forces 13 101 14 [1,2,0,0,5,7,13,9,11,8,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step256508 : Forces 13 101 13 [1,2,0,0,5,7,0,9,11,8,6,4] [] Required := by
  refine splitGap ?_ step350389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350390⟩, step350391⟩, True.intro⟩, True.intro⟩, step350392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169022 : Forces 13 101 12 [1,2,0,0,5,7,0,9,11,8,6,4] [] Required := by
  refine advance 4 6 ?_ step256508
  decide +kernel

theorem step103205 : Forces 13 101 11 [1,2,0,0,5,7,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step169018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169019⟩, step169020⟩, True.intro⟩, True.intro⟩, step169021⟩, True.intro⟩, step169022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52204 : Forces 13 101 10 [1,2,0,0,5,7,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103205
  decide +kernel

theorem step52205 : Forces 13 101 10 [1,2,0,0,5,7,0,0,9,8,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23361 : Forces 13 101 9 [1,2,0,0,5,7,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step52200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52201⟩, step52202⟩, True.intro⟩, True.intro⟩, step52203⟩, step52204⟩, step52205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10768 : Forces 13 101 8 [1,2,0,0,5,7,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23356⟩, step23357⟩, True.intro⟩, True.intro⟩, step23358⟩, step23359⟩, step23360⟩, step23361⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
