import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39392 : Forces 13 101 9 [1,5,0,0,7,4,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step82180 : Forces 13 101 10 [1,5,8,0,7,4,0,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step82181 : Forces 13 101 10 [1,5,8,9,7,4,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step82182 : Forces 13 101 10 [1,5,8,0,7,4,9,3,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step82183 : Forces 13 101 10 [1,5,8,0,7,4,0,3,9,0,0,2] [] Required := by
  refine priced 10000 [(395,p 0x32c98a48c520a92730939468c41862083102),(131,p 0x32c98a48c520990730839468c41862083102),(395,p 0x32c98a48c520990730839468a41852082902),(132,p 0xc94a50839c2108),(1052,p 0x64a52841ce),(132,p 0x325294)] ?_
  decide +kernel

theorem step142975 : Forces 13 101 11 [1,5,8,0,7,4,0,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142976 : Forces 13 101 11 [1,5,8,10,7,4,0,3,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142977 : Forces 13 101 11 [1,5,8,0,7,4,10,3,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142978 : Forces 13 101 11 [1,5,8,0,7,4,0,3,10,9,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step440329 : Forces 13 101 16 [1,5,8,0,7,4,0,3,0,9,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440330 : Forces 13 101 16 [1,5,8,15,7,4,0,3,0,9,10,2] [] Required := by
  refine priced 10001 [(335,p 0x64c4a0992730839441c8),(439,p 0x3262504c939841ca),(105,p 0x32625044839841ca),(167,p 0x1525282241cc),(460,p 0x1325282241cc)] ?_
  decide +kernel

theorem step440331 : Forces 13 101 16 [1,5,8,0,7,4,15,3,0,9,10,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step447737 : Forces 13 101 17 [1,5,8,0,7,4,0,3,15,9,10,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447738 : Forces 13 101 17 [1,5,8,16,7,4,0,3,15,9,10,2] [] Required := by
  refine collision 1 5 8 12 36 ?_
  decide +kernel

theorem step447739 : Forces 13 101 17 [1,5,8,0,7,4,16,3,15,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step440332 : Forces 13 101 16 [1,5,8,0,7,4,0,3,15,9,10,2] [] Required := by
  refine splitGap ?_ step447737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447738⟩, True.intro⟩, True.intro⟩, step447739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422426 : Forces 13 101 15 [1,5,8,0,7,4,0,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step440329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440330⟩, True.intro⟩, True.intro⟩, step440331⟩, True.intro⟩, step440332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384747 : Forces 13 101 14 [1,5,8,0,7,4,0,3,0,9,10,2] [] Required := by
  refine advance 0 3 ?_ step422426
  decide +kernel

theorem step314251 : Forces 13 101 13 [1,5,8,0,7,4,0,3,0,9,10,2] [] Required := by
  refine advance 1 3 ?_ step384747
  decide +kernel

theorem step220972 : Forces 13 101 12 [1,5,8,0,7,4,0,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step314251
  decide +kernel

theorem step142979 : Forces 13 101 11 [1,5,8,0,7,4,0,3,0,9,10,2] [] Required := by
  refine advance 4 6 ?_ step220972
  decide +kernel

theorem step82184 : Forces 13 101 10 [1,5,8,0,7,4,0,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step142975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142976⟩, True.intro⟩, True.intro⟩, step142977⟩, True.intro⟩, step142978⟩, True.intro⟩, step142979⟩, True.intro⟩
  decide +kernel

theorem step82185 : Forces 13 101 10 [1,5,8,0,7,4,0,3,0,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step39393 : Forces 13 101 9 [1,5,8,0,7,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step82180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82181⟩, True.intro⟩, True.intro⟩, step82182⟩, True.intro⟩, step82183⟩, step82184⟩, step82185⟩, True.intro⟩
  decide +kernel

theorem step39394 : Forces 13 101 9 [1,5,0,8,7,4,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step39395 : Forces 13 101 9 [1,5,0,0,7,4,8,3,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39396 : Forces 13 101 9 [1,5,0,0,7,4,0,3,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step82186 : Forces 13 101 10 [1,5,0,0,7,4,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142980 : Forces 13 101 11 [1,5,9,0,7,4,0,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142981 : Forces 13 101 11 [1,5,9,10,7,4,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142982 : Forces 13 101 11 [1,5,9,0,7,4,10,3,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step142983 : Forces 13 101 11 [1,5,9,0,7,4,0,3,10,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step384748 : Forces 13 101 14 [1,5,9,0,7,4,0,3,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384749 : Forces 13 101 14 [1,5,9,13,7,4,0,3,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step384750 : Forces 13 101 14 [1,5,9,0,7,4,13,3,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step450094 : Forces 13 101 18 [1,5,9,0,7,4,0,3,13,8,10,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450095 : Forces 13 101 18 [1,5,9,17,7,4,0,3,13,8,10,2] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step450096 : Forces 13 101 18 [1,5,9,0,7,4,17,3,13,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step447740 : Forces 13 101 17 [1,5,9,0,7,4,0,3,13,8,10,2] [] Required := by
  refine splitGap ?_ step450094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450095⟩, True.intro⟩, True.intro⟩, step450096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440333 : Forces 13 101 16 [1,5,9,0,7,4,0,3,13,8,10,2] [] Required := by
  refine advance 7 9 ?_ step447740
  decide +kernel

theorem step422427 : Forces 13 101 15 [1,5,9,0,7,4,0,3,13,8,10,2] [] Required := by
  refine advance 0 3 ?_ step440333
  decide +kernel

theorem step384751 : Forces 13 101 14 [1,5,9,0,7,4,0,3,13,8,10,2] [] Required := by
  refine advance 1 3 ?_ step422427
  decide +kernel

theorem step314252 : Forces 13 101 13 [1,5,9,0,7,4,0,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step384748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384749⟩, True.intro⟩, True.intro⟩, step384750⟩, True.intro⟩, step384751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220973 : Forces 13 101 12 [1,5,9,0,7,4,0,3,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step314252
  decide +kernel

theorem step142984 : Forces 13 101 11 [1,5,9,0,7,4,0,3,0,8,10,2] [] Required := by
  refine advance 4 6 ?_ step220973
  decide +kernel

theorem step82187 : Forces 13 101 10 [1,5,9,0,7,4,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142981⟩, True.intro⟩, True.intro⟩, step142982⟩, True.intro⟩, step142983⟩, True.intro⟩, step142984⟩, True.intro⟩
  decide +kernel

theorem step82188 : Forces 13 101 10 [1,5,0,9,7,4,0,3,0,8,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82189 : Forces 13 101 10 [1,5,0,0,7,4,9,3,0,8,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step82190 : Forces 13 101 10 [1,5,0,0,7,4,0,3,9,8,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step82191 : Forces 13 101 10 [1,5,0,0,7,4,0,3,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step39397 : Forces 13 101 9 [1,5,0,0,7,4,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step82186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82187⟩, step82188⟩, True.intro⟩, True.intro⟩, step82189⟩, True.intro⟩, step82190⟩, True.intro⟩, step82191⟩, True.intro⟩
  decide +kernel

theorem step82192 : Forces 13 101 10 [1,5,0,0,7,4,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314253 : Forces 13 101 13 [1,5,9,0,7,4,0,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314254 : Forces 13 101 13 [1,5,9,12,7,4,0,3,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314255 : Forces 13 101 13 [1,5,9,0,7,4,12,3,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step314256 : Forces 13 101 13 [1,5,9,0,7,4,0,3,12,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step384752 : Forces 13 101 14 [1,5,9,0,7,4,0,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384753 : Forces 13 101 14 [1,5,9,13,7,4,0,3,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step384754 : Forces 13 101 14 [1,5,9,0,7,4,13,3,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step450097 : Forces 13 101 18 [1,5,9,0,7,4,0,3,13,12,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450098 : Forces 13 101 18 [1,5,9,17,7,4,0,3,13,12,8,2] [] Required := by
  refine collision 2 5 8 11 33 ?_
  decide +kernel

theorem step450099 : Forces 13 101 18 [1,5,9,0,7,4,17,3,13,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step447741 : Forces 13 101 17 [1,5,9,0,7,4,0,3,13,12,8,2] [] Required := by
  refine splitGap ?_ step450097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450098⟩, True.intro⟩, True.intro⟩, step450099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440334 : Forces 13 101 16 [1,5,9,0,7,4,0,3,13,12,8,2] [] Required := by
  refine advance 7 9 ?_ step447741
  decide +kernel

theorem step422428 : Forces 13 101 15 [1,5,9,0,7,4,0,3,13,12,8,2] [] Required := by
  refine advance 0 3 ?_ step440334
  decide +kernel

theorem step384755 : Forces 13 101 14 [1,5,9,0,7,4,0,3,13,12,8,2] [] Required := by
  refine advance 1 3 ?_ step422428
  decide +kernel

theorem step314257 : Forces 13 101 13 [1,5,9,0,7,4,0,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step384752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384753⟩, True.intro⟩, True.intro⟩, step384754⟩, True.intro⟩, step384755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220974 : Forces 13 101 12 [1,5,9,0,7,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314254⟩, True.intro⟩, True.intro⟩, step314255⟩, True.intro⟩, step314256⟩, step314257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142985 : Forces 13 101 11 [1,5,9,0,7,4,0,3,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step220974
  decide +kernel

theorem step82193 : Forces 13 101 10 [1,5,9,0,7,4,0,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142985
  decide +kernel

theorem step82194 : Forces 13 101 10 [1,5,0,9,7,4,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step82195 : Forces 13 101 10 [1,5,0,0,7,4,9,3,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938d1c318818c2)] ?_
  decide +kernel

theorem step82196 : Forces 13 101 10 [1,5,0,0,7,4,0,3,9,0,8,2] [] Required := by
  refine priced 9997 [(612,p 0x19314918a41528e612729134618830c2),(204,p 0x19314918a41524e612728d2c418820c2),(1225,p 0xa52818c6)] ?_
  decide +kernel

theorem step314258 : Forces 13 101 13 [1,5,0,0,7,4,0,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314259 : Forces 13 101 13 [1,5,12,0,7,4,0,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314260 : Forces 13 101 13 [1,5,0,12,7,4,0,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step314261 : Forces 13 101 13 [1,5,0,0,7,4,12,3,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step384756 : Forces 13 101 14 [1,5,0,0,7,4,0,3,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step384757 : Forces 13 101 14 [1,5,13,0,7,4,0,3,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384758 : Forces 13 101 14 [1,5,0,13,7,4,0,3,12,9,8,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step384759 : Forces 13 101 14 [1,5,0,0,7,4,13,3,12,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step314262 : Forces 13 101 13 [1,5,0,0,7,4,0,3,12,9,8,2] [] Required := by
  refine splitGap ?_ step384756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384757⟩, step384758⟩, True.intro⟩, True.intro⟩, step384759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220975 : Forces 13 101 12 [1,5,0,0,7,4,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step314258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314259⟩, step314260⟩, True.intro⟩, True.intro⟩, step314261⟩, True.intro⟩, step314262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142986 : Forces 13 101 11 [1,5,0,0,7,4,0,3,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step220975
  decide +kernel

theorem step82197 : Forces 13 101 10 [1,5,0,0,7,4,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step142986
  decide +kernel

theorem step39398 : Forces 13 101 9 [1,5,0,0,7,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step82192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82193⟩, step82194⟩, True.intro⟩, True.intro⟩, step82195⟩, True.intro⟩, step82196⟩, step82197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17717 : Forces 13 101 8 [1,5,0,0,7,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39393⟩, step39394⟩, True.intro⟩, True.intro⟩, step39395⟩, True.intro⟩, step39396⟩, step39397⟩, step39398⟩, True.intro⟩
  decide +kernel

theorem step17718 : Forces 13 101 8 [1,5,0,0,0,4,7,3,0,0,0,2] [] Required := by
  refine priced 10003 [(111,p 0xcb2c98940c49c624c55344818840c2),(195,p 0xcb2c98940a49c524c44f24418820c2),(750,p 0xcb2a94940949c4a4c44d24418820c2),(527,p 0x32ca64a5034b1c318818c2),(750,p 0x19294a1218c6)] ?_
  decide +kernel

theorem step39399 : Forces 13 101 9 [1,5,0,0,0,4,0,3,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82198 : Forces 13 101 10 [1,5,8,0,0,4,0,3,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step82199 : Forces 13 101 10 [1,5,8,9,0,4,0,3,7,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step82200 : Forces 13 101 10 [1,5,8,0,9,4,0,3,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step82201 : Forces 13 101 10 [1,5,8,0,0,4,9,3,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step82202 : Forces 13 101 10 [1,5,8,0,0,4,0,3,7,9,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316918b41528e62268c41862083102),(454,p 0x3262d4316918b41524e61e68a41842082102),(455,p 0x3262d44483986922106),(454,p 0x316b1a2108)] ?_
  decide +kernel

theorem step314263 : Forces 13 101 13 [1,5,8,0,0,4,0,3,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step440335 : Forces 13 101 16 [1,5,8,12,0,4,0,3,7,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447742 : Forces 13 101 17 [1,5,8,12,15,4,0,3,7,0,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447743 : Forces 13 101 17 [1,5,8,12,15,4,16,3,7,0,9,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step447744 : Forces 13 101 17 [1,5,8,12,15,4,0,3,7,16,9,2] [] Required := by
  refine collision 3 5 9 12 27 ?_
  decide +kernel

theorem step440336 : Forces 13 101 16 [1,5,8,12,15,4,0,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step447742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447743⟩, True.intro⟩, True.intro⟩, step447744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440337 : Forces 13 101 16 [1,5,8,12,0,4,15,3,7,0,9,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step440338 : Forces 13 101 16 [1,5,8,12,0,4,0,3,7,15,9,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step422429 : Forces 13 101 15 [1,5,8,12,0,4,0,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step440335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440336⟩, True.intro⟩, step440337⟩, True.intro⟩, True.intro⟩, step440338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384760 : Forces 13 101 14 [1,5,8,12,0,4,0,3,7,0,9,2] [] Required := by
  refine advance 0 3 ?_ step422429
  decide +kernel

theorem step314264 : Forces 13 101 13 [1,5,8,12,0,4,0,3,7,0,9,2] [] Required := by
  refine advance 1 3 ?_ step384760
  decide +kernel

theorem step314265 : Forces 13 101 13 [1,5,8,0,12,4,0,3,7,0,9,2] [] Required := by
  refine priced 10003 [(513,p 0xc98a48c520a92730939468c41862083102),(513,p 0xc98a48c520992730839468a41842082102),(256,p 0x52944473982108)] ?_
  decide +kernel

theorem step314266 : Forces 13 101 13 [1,5,8,0,0,4,12,3,7,0,9,2] [] Required := by
  refine priced 10002 [(1429,p 0x1931491e58841842082102),(1428,p 0xa5286922106),(1429,p 0x294a)] ?_
  decide +kernel

theorem step314267 : Forces 13 101 13 [1,5,8,0,0,4,0,3,7,12,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step220976 : Forces 13 101 12 [1,5,8,0,0,4,0,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step314263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314264⟩, step314265⟩, True.intro⟩, step314266⟩, True.intro⟩, True.intro⟩, step314267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142987 : Forces 13 101 11 [1,5,8,0,0,4,0,3,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step220976
  decide +kernel

theorem step82203 : Forces 13 101 10 [1,5,8,0,0,4,0,3,7,0,9,2] [] Required := by
  refine advance 7 9 ?_ step142987
  decide +kernel

theorem step39400 : Forces 13 101 9 [1,5,8,0,0,4,0,3,7,0,0,2] [] Required := by
  refine splitGap ?_ step82198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82199⟩, step82200⟩, True.intro⟩, step82201⟩, True.intro⟩, True.intro⟩, step82202⟩, step82203⟩, True.intro⟩
  decide +kernel

theorem step39401 : Forces 13 101 9 [1,5,0,8,0,4,0,3,7,0,0,2] [] Required := by
  refine priced 9997 [(420,p 0x659314918a41528e626414834618830c2),(504,p 0x659314918a41324e61e31482c418820c2),(168,p 0x659294914a41324e61a314824418820c2),(421,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step39402 : Forces 13 101 9 [1,5,0,0,8,4,0,3,7,0,0,2] [] Required := by
  refine priced 10000 [(111,p 0x659314918a41524e612729134618830c2),(111,p 0x659314918a41524e612728d34618830c2),(667,p 0x659314918a41524e612728d2c518828c2),(111,p 0x659314918a41324e610728d2c518828c2),(111,p 0xc94a5091c318818c2)] ?_
  decide +kernel

theorem step39403 : Forces 13 101 9 [1,5,0,0,0,4,8,3,7,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0x659314918a40c51c628c55344818840c2),(238,p 0x32c96a48a520528e44f24418820c2),(833,p 0x32c94a48a520528e44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step39404 : Forces 13 101 9 [1,5,0,0,0,4,0,3,7,8,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step39405 : Forces 13 101 9 [1,5,0,0,0,4,0,3,7,0,8,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step17719 : Forces 13 101 8 [1,5,0,0,0,4,0,3,7,0,0,2] [] Required := by
  refine splitGap ?_ step39399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39400⟩, step39401⟩, step39402⟩, True.intro⟩, step39403⟩, True.intro⟩, True.intro⟩, step39404⟩, step39405⟩, True.intro⟩
  decide +kernel

theorem step39406 : Forces 13 101 9 [1,5,0,0,0,4,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82204 : Forces 13 101 10 [1,5,8,0,0,4,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82205 : Forces 13 101 10 [1,5,8,9,0,4,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82206 : Forces 13 101 10 [1,5,8,0,9,4,0,3,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step82207 : Forces 13 101 10 [1,5,8,0,0,4,9,3,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step82208 : Forces 13 101 10 [1,5,8,0,0,4,0,3,9,7,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316918b41528e62268c41862083102),(454,p 0x3262d4316918b41524e61e68a41842082102),(455,p 0x3262d44483986922106),(454,p 0x316b1a2108)] ?_
  decide +kernel

theorem step142988 : Forces 13 101 11 [1,5,8,0,0,4,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step142989 : Forces 13 101 11 [1,5,8,10,0,4,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step142990 : Forces 13 101 11 [1,5,8,0,10,4,0,3,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step142991 : Forces 13 101 11 [1,5,8,0,0,4,10,3,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142992 : Forces 13 101 11 [1,5,8,0,0,4,0,3,10,7,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step82209 : Forces 13 101 10 [1,5,8,0,0,4,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142989⟩, step142990⟩, True.intro⟩, step142991⟩, True.intro⟩, step142992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39407 : Forces 13 101 9 [1,5,8,0,0,4,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step82204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82205⟩, step82206⟩, True.intro⟩, step82207⟩, True.intro⟩, step82208⟩, True.intro⟩, step82209⟩, True.intro⟩
  decide +kernel

theorem step82210 : Forces 13 101 10 [1,5,0,8,0,4,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82211 : Forces 13 101 10 [1,5,9,8,0,4,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82212 : Forces 13 101 10 [1,5,0,8,9,4,0,3,0,7,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142993 : Forces 13 101 11 [1,5,0,8,0,4,9,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142994 : Forces 13 101 11 [1,5,10,8,0,4,9,3,0,7,0,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step142995 : Forces 13 101 11 [1,5,0,8,10,4,9,3,0,7,0,2] [] Required := by
  refine priced 9993 [(265,p 0x19316a326250312718930a4944a4844818840c2),(177,p 0xc98b519312818938a4984a4a34518828c2),(1151,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step142996 : Forces 13 101 11 [1,5,0,8,0,4,9,3,10,7,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step142997 : Forces 13 101 11 [1,5,0,8,0,4,9,3,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step82213 : Forces 13 101 10 [1,5,0,8,0,4,9,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142994⟩, True.intro⟩, step142995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142996⟩, True.intro⟩, step142997⟩, True.intro⟩
  decide +kernel

theorem step82214 : Forces 13 101 10 [1,5,0,8,0,4,0,3,9,7,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142998 : Forces 13 101 11 [1,5,0,8,0,4,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142999 : Forces 13 101 11 [1,5,10,8,0,4,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step143000 : Forces 13 101 11 [1,5,0,8,10,4,0,3,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step314268 : Forces 13 101 13 [1,5,0,8,0,4,10,3,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314269 : Forces 13 101 13 [1,5,12,8,0,4,10,3,0,7,9,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step314270 : Forces 13 101 13 [1,5,0,8,12,4,10,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step314271 : Forces 13 101 13 [1,5,0,8,0,4,10,3,12,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step220977 : Forces 13 101 12 [1,5,0,8,0,4,10,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step314268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314269⟩, True.intro⟩, step314270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143001 : Forces 13 101 11 [1,5,0,8,0,4,10,3,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step220977
  decide +kernel

theorem step143002 : Forces 13 101 11 [1,5,0,8,0,4,0,3,10,7,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step82215 : Forces 13 101 10 [1,5,0,8,0,4,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142999⟩, True.intro⟩, step143000⟩, True.intro⟩, step143001⟩, True.intro⟩, step143002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39408 : Forces 13 101 9 [1,5,0,8,0,4,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step82210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82211⟩, True.intro⟩, step82212⟩, True.intro⟩, step82213⟩, True.intro⟩, step82214⟩, True.intro⟩, step82215⟩, True.intro⟩
  decide +kernel

theorem step82216 : Forces 13 101 10 [1,5,0,0,8,4,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143003 : Forces 13 101 11 [1,5,9,0,8,4,0,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143004 : Forces 13 101 11 [1,5,9,10,8,4,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step143005 : Forces 13 101 11 [1,5,9,0,8,4,10,3,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step143006 : Forces 13 101 11 [1,5,9,0,8,4,0,3,10,7,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step143007 : Forces 13 101 11 [1,5,9,0,8,4,0,3,0,7,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step82217 : Forces 13 101 10 [1,5,9,0,8,4,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step143003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143004⟩, True.intro⟩, True.intro⟩, step143005⟩, True.intro⟩, step143006⟩, True.intro⟩, step143007⟩, True.intro⟩
  decide +kernel

theorem step82218 : Forces 13 101 10 [1,5,0,9,8,4,0,3,0,7,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82219 : Forces 13 101 10 [1,5,0,0,8,4,9,3,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step82220 : Forces 13 101 10 [1,5,0,0,8,4,0,3,9,7,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step143008 : Forces 13 101 11 [1,5,0,0,8,4,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step143009 : Forces 13 101 11 [1,5,10,0,8,4,0,3,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step143010 : Forces 13 101 11 [1,5,0,10,8,4,0,3,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step143011 : Forces 13 101 11 [1,5,0,0,8,4,10,3,0,7,9,2] [] Required := by
  refine priced 9996 [(185,p 0x64c4a0624e31261892954c818840c2),(185,p 0x64c4a0624e292614929344618830c2),(1297,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step143012 : Forces 13 101 11 [1,5,0,0,8,4,0,3,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step82221 : Forces 13 101 10 [1,5,0,0,8,4,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step143008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143009⟩, step143010⟩, True.intro⟩, True.intro⟩, step143011⟩, True.intro⟩, step143012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39409 : Forces 13 101 9 [1,5,0,0,8,4,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step82216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82217⟩, step82218⟩, True.intro⟩, True.intro⟩, step82219⟩, True.intro⟩, step82220⟩, True.intro⟩, step82221⟩, True.intro⟩
  decide +kernel

theorem step39410 : Forces 13 101 9 [1,5,0,0,0,4,8,3,0,7,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940a49c524c4512c418820c2),(978,p 0x3262d454a4a04a4e44d24418820c2),(55,p 0x19316a264a5034924318818c2),(543,p 0x19316a264a503491c318818c2),(544,p 0xc5ac2108)] ?_
  decide +kernel

theorem step39411 : Forces 13 101 9 [1,5,0,0,0,4,0,3,8,7,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step82222 : Forces 13 101 10 [1,5,0,0,0,4,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step82223 : Forces 13 101 10 [1,5,9,0,0,4,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step220978 : Forces 13 101 12 [1,5,0,9,0,4,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220979 : Forces 13 101 12 [1,5,11,9,0,4,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220980 : Forces 13 101 12 [1,5,0,9,11,4,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step220981 : Forces 13 101 12 [1,5,0,9,0,4,11,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step220982 : Forces 13 101 12 [1,5,0,9,0,4,0,3,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143013 : Forces 13 101 11 [1,5,0,9,0,4,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220979⟩, True.intro⟩, step220980⟩, True.intro⟩, step220981⟩, True.intro⟩, step220982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82224 : Forces 13 101 10 [1,5,0,9,0,4,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step143013
  decide +kernel

theorem step220983 : Forces 13 101 12 [1,5,0,0,9,4,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220984 : Forces 13 101 12 [1,5,11,0,9,4,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step314272 : Forces 13 101 13 [1,5,0,11,9,4,0,3,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314273 : Forces 13 101 13 [1,5,12,11,9,4,0,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step314274 : Forces 13 101 13 [1,5,0,11,9,4,12,3,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step314275 : Forces 13 101 13 [1,5,0,11,9,4,0,3,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220985 : Forces 13 101 12 [1,5,0,11,9,4,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step314272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314274⟩, True.intro⟩, step314275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220986 : Forces 13 101 12 [1,5,0,0,9,4,11,3,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step220987 : Forces 13 101 12 [1,5,0,0,9,4,0,3,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step143014 : Forces 13 101 11 [1,5,0,0,9,4,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220984⟩, step220985⟩, True.intro⟩, True.intro⟩, step220986⟩, True.intro⟩, step220987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82225 : Forces 13 101 10 [1,5,0,0,9,4,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step143014
  decide +kernel

theorem step82226 : Forces 13 101 10 [1,5,0,0,0,4,9,3,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step82227 : Forces 13 101 10 [1,5,0,0,0,4,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step39412 : Forces 13 101 9 [1,5,0,0,0,4,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step82222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82223⟩, step82224⟩, step82225⟩, True.intro⟩, step82226⟩, True.intro⟩, step82227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17720 : Forces 13 101 8 [1,5,0,0,0,4,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step39406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39407⟩, step39408⟩, step39409⟩, True.intro⟩, step39410⟩, True.intro⟩, step39411⟩, True.intro⟩, step39412⟩, True.intro⟩
  decide +kernel

end Pure13L101
