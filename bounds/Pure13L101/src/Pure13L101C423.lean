import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27951 : Forces 13 101 9 [1,4,7,0,6,0,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step27952 : Forces 13 101 9 [1,4,7,8,6,0,0,2,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step59960 : Forces 13 101 10 [1,4,7,0,6,8,0,2,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step59961 : Forces 13 101 10 [1,4,7,9,6,8,0,2,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step59962 : Forces 13 101 10 [1,4,7,0,6,8,9,2,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step59963 : Forces 13 101 10 [1,4,7,0,6,8,0,2,9,0,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step112500 : Forces 13 101 11 [1,4,7,0,6,8,0,2,0,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112501 : Forces 13 101 11 [1,4,7,10,6,8,0,2,0,9,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112502 : Forces 13 101 11 [1,4,7,0,6,8,10,2,0,9,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112503 : Forces 13 101 11 [1,4,7,0,6,8,0,2,10,9,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step433852 : Forces 13 101 16 [1,4,7,0,6,8,0,2,0,9,10,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433853 : Forces 13 101 16 [1,4,7,15,6,8,0,2,0,9,10,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step445092 : Forces 13 101 17 [1,4,7,0,6,8,15,2,0,9,10,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445093 : Forces 13 101 17 [1,4,7,16,6,8,15,2,0,9,10,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step445094 : Forces 13 101 17 [1,4,7,0,6,8,15,2,16,9,10,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step433854 : Forces 13 101 16 [1,4,7,0,6,8,15,2,0,9,10,3] [] Required := by
  refine splitGap ?_ step445092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433855 : Forces 13 101 16 [1,4,7,0,6,8,0,2,15,9,10,3] [] Required := by
  refine priced 10004 [(667,p 0xa92730839468c41862083102),(2000,p 0x839c2108)] ?_
  decide +kernel

theorem step408161 : Forces 13 101 15 [1,4,7,0,6,8,0,2,0,9,10,3] [] Required := by
  refine splitGap ?_ step433852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433853⟩, True.intro⟩, True.intro⟩, step433854⟩, True.intro⟩, step433855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357597 : Forces 13 101 14 [1,4,7,0,6,8,0,2,0,9,10,3] [] Required := by
  refine advance 4 6 ?_ step408161
  decide +kernel

theorem step268055 : Forces 13 101 13 [1,4,7,0,6,8,0,2,0,9,10,3] [] Required := by
  refine advance 10 12 ?_ step357597
  decide +kernel

theorem step180091 : Forces 13 101 12 [1,4,7,0,6,8,0,2,0,9,10,3] [] Required := by
  refine advance 0 3 ?_ step268055
  decide +kernel

theorem step112504 : Forces 13 101 11 [1,4,7,0,6,8,0,2,0,9,10,3] [] Required := by
  refine advance 1 3 ?_ step180091
  decide +kernel

theorem step59964 : Forces 13 101 10 [1,4,7,0,6,8,0,2,0,9,0,3] [] Required := by
  refine splitGap ?_ step112500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112501⟩, True.intro⟩, True.intro⟩, step112502⟩, True.intro⟩, step112503⟩, True.intro⟩, step112504⟩, True.intro⟩
  decide +kernel

theorem step59965 : Forces 13 101 10 [1,4,7,0,6,8,0,2,0,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27953 : Forces 13 101 9 [1,4,7,0,6,8,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step59960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59961⟩, True.intro⟩, True.intro⟩, step59962⟩, True.intro⟩, step59963⟩, step59964⟩, step59965⟩, True.intro⟩
  decide +kernel

theorem step27954 : Forces 13 101 9 [1,4,7,0,6,0,8,2,0,0,0,3] [] Required := by
  refine priced 9998 [(357,p 0x65964a4a0524e44831478a41852082902),(357,p 0x6595ca4a0524e44831478a41852082902),(357,p 0x6595ca4a0524e44831458a41852082902),(2143,p 0x195494a4318c)] ?_
  decide +kernel

theorem step27955 : Forces 13 101 9 [1,4,7,0,6,0,0,2,8,0,0,3] [] Required := by
  refine priced 20 [(2,p 0x659314918a4154c831468c41852082902),(1,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step59966 : Forces 13 101 10 [1,4,7,0,6,0,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step59967 : Forces 13 101 10 [1,4,7,9,6,0,0,2,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step112505 : Forces 13 101 11 [1,4,7,0,6,9,0,2,0,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112506 : Forces 13 101 11 [1,4,7,10,6,9,0,2,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112507 : Forces 13 101 11 [1,4,7,0,6,9,10,2,0,8,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112508 : Forces 13 101 11 [1,4,7,0,6,9,0,2,10,8,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step408162 : Forces 13 101 15 [1,4,7,0,6,9,0,2,0,8,10,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408163 : Forces 13 101 15 [1,4,7,14,6,9,0,2,0,8,10,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step449383 : Forces 13 101 18 [1,4,7,0,6,9,14,2,0,8,10,3] [17] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step449384 : Forces 13 101 18 [1,4,7,17,6,9,14,2,0,8,10,3] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step449385 : Forces 13 101 18 [1,4,7,0,6,9,14,2,17,8,10,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step445095 : Forces 13 101 17 [1,4,7,0,6,9,14,2,0,8,10,3] [] Required := by
  refine splitGap ?_ step449383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433856 : Forces 13 101 16 [1,4,7,0,6,9,14,2,0,8,10,3] [] Required := by
  refine advance 6 8 ?_ step445095
  decide +kernel

theorem step408164 : Forces 13 101 15 [1,4,7,0,6,9,14,2,0,8,10,3] [] Required := by
  refine advance 4 6 ?_ step433856
  decide +kernel

theorem step408165 : Forces 13 101 15 [1,4,7,0,6,9,0,2,14,8,10,3] [] Required := by
  refine priced 11 [(1,p 0xa92730839468c41852082902),(1,p 0x839c2108)] ?_
  decide +kernel

theorem step357598 : Forces 13 101 14 [1,4,7,0,6,9,0,2,0,8,10,3] [] Required := by
  refine splitGap ?_ step408162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408163⟩, True.intro⟩, True.intro⟩, step408164⟩, True.intro⟩, step408165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268056 : Forces 13 101 13 [1,4,7,0,6,9,0,2,0,8,10,3] [] Required := by
  refine advance 10 12 ?_ step357598
  decide +kernel

theorem step180092 : Forces 13 101 12 [1,4,7,0,6,9,0,2,0,8,10,3] [] Required := by
  refine advance 0 3 ?_ step268056
  decide +kernel

theorem step112509 : Forces 13 101 11 [1,4,7,0,6,9,0,2,0,8,10,3] [] Required := by
  refine advance 1 3 ?_ step180092
  decide +kernel

theorem step59968 : Forces 13 101 10 [1,4,7,0,6,9,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step112505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112506⟩, True.intro⟩, True.intro⟩, step112507⟩, True.intro⟩, step112508⟩, True.intro⟩, step112509⟩, True.intro⟩
  decide +kernel

theorem step59969 : Forces 13 101 10 [1,4,7,0,6,0,9,2,0,8,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step59970 : Forces 13 101 10 [1,4,7,0,6,0,0,2,9,8,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step59971 : Forces 13 101 10 [1,4,7,0,6,0,0,2,0,8,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27956 : Forces 13 101 9 [1,4,7,0,6,0,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step59966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59967⟩, True.intro⟩, step59968⟩, step59969⟩, True.intro⟩, step59970⟩, True.intro⟩, step59971⟩, True.intro⟩
  decide +kernel

theorem step27957 : Forces 13 101 9 [1,4,7,0,6,0,0,2,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12761 : Forces 13 101 8 [1,4,7,0,6,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27952⟩, True.intro⟩, step27953⟩, step27954⟩, True.intro⟩, step27955⟩, step27956⟩, step27957⟩, True.intro⟩
  decide +kernel

theorem step12762 : Forces 13 101 8 [1,4,0,7,6,0,0,2,0,0,0,3] [] Required := by
  refine priced 10005 [(435,p 0xcb2c9894154c8314418834618830c2),(522,p 0xcb2c98941544831439882c518828c2),(86,p 0x32529444631818c6),(87,p 0x19294a22318c),(87,p 0x64a52841ce)] ?_
  decide +kernel

theorem step27958 : Forces 13 101 9 [1,4,0,0,6,7,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step27959 : Forces 13 101 9 [1,4,8,0,6,7,0,2,0,0,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step27960 : Forces 13 101 9 [1,4,0,8,6,7,0,2,0,0,0,3] [] Required := by
  refine priced 204 [(1,p 0x65964c4a0c96730a39449c844818840c2),(6,p 0x65964c4a0a92730839441c83c618830c2),(12,p 0x65964c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step27961 : Forces 13 101 9 [1,4,0,0,6,7,8,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step27962 : Forces 13 101 9 [1,4,0,0,6,7,0,2,8,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step59972 : Forces 13 101 10 [1,4,0,0,6,7,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step59973 : Forces 13 101 10 [1,4,9,0,6,7,0,2,0,8,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step59974 : Forces 13 101 10 [1,4,0,9,6,7,0,2,0,8,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step59975 : Forces 13 101 10 [1,4,0,0,6,7,9,2,0,8,0,3] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544818840c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step59976 : Forces 13 101 10 [1,4,0,0,6,7,0,2,9,8,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step112510 : Forces 13 101 11 [1,4,0,0,6,7,0,2,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180093 : Forces 13 101 12 [1,4,10,0,6,7,0,2,0,8,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step180094 : Forces 13 101 12 [1,4,10,11,6,7,0,2,0,8,9,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step180095 : Forces 13 101 12 [1,4,10,0,6,7,11,2,0,8,9,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step180096 : Forces 13 101 12 [1,4,10,0,6,7,0,2,11,8,9,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step112511 : Forces 13 101 11 [1,4,10,0,6,7,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step180093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180094⟩, True.intro⟩, True.intro⟩, step180095⟩, True.intro⟩, step180096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112512 : Forces 13 101 11 [1,4,0,10,6,7,0,2,0,8,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112513 : Forces 13 101 11 [1,4,0,0,6,7,10,2,0,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112514 : Forces 13 101 11 [1,4,0,0,6,7,0,2,10,8,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59977 : Forces 13 101 10 [1,4,0,0,6,7,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step112510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112511⟩, step112512⟩, True.intro⟩, True.intro⟩, step112513⟩, True.intro⟩, step112514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27963 : Forces 13 101 9 [1,4,0,0,6,7,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step59972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59973⟩, step59974⟩, True.intro⟩, True.intro⟩, step59975⟩, True.intro⟩, step59976⟩, True.intro⟩, step59977⟩, True.intro⟩
  decide +kernel

theorem step59978 : Forces 13 101 10 [1,4,0,0,6,7,0,2,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step59979 : Forces 13 101 10 [1,4,9,0,6,7,0,2,0,0,8,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step59980 : Forces 13 101 10 [1,4,0,9,6,7,0,2,0,0,8,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step59981 : Forces 13 101 10 [1,4,0,0,6,7,9,2,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59982 : Forces 13 101 10 [1,4,0,0,6,7,0,2,9,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step112515 : Forces 13 101 11 [1,4,0,0,6,7,0,2,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step268057 : Forces 13 101 13 [1,4,10,0,6,7,0,2,0,9,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step268058 : Forces 13 101 13 [1,4,10,12,6,7,0,2,0,9,8,3] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c8),(834,p 0x64c4a0990730839441c8)] ?_
  decide +kernel

theorem step268059 : Forces 13 101 13 [1,4,10,0,6,7,12,2,0,9,8,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step268060 : Forces 13 101 13 [1,4,10,0,6,7,0,2,12,9,8,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step180097 : Forces 13 101 12 [1,4,10,0,6,7,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step268057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268058⟩, True.intro⟩, True.intro⟩, step268059⟩, True.intro⟩, step268060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112516 : Forces 13 101 11 [1,4,10,0,6,7,0,2,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step180097
  decide +kernel

theorem step112517 : Forces 13 101 11 [1,4,0,10,6,7,0,2,0,9,8,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112518 : Forces 13 101 11 [1,4,0,0,6,7,10,2,0,9,8,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step112519 : Forces 13 101 11 [1,4,0,0,6,7,0,2,10,9,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step59983 : Forces 13 101 10 [1,4,0,0,6,7,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step112515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112516⟩, step112517⟩, True.intro⟩, True.intro⟩, step112518⟩, True.intro⟩, step112519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27964 : Forces 13 101 9 [1,4,0,0,6,7,0,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step59978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59979⟩, step59980⟩, True.intro⟩, True.intro⟩, step59981⟩, True.intro⟩, step59982⟩, step59983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12763 : Forces 13 101 8 [1,4,0,0,6,7,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27959⟩, step27960⟩, True.intro⟩, True.intro⟩, step27961⟩, True.intro⟩, step27962⟩, step27963⟩, step27964⟩, True.intro⟩
  decide +kernel

theorem step27965 : Forces 13 101 9 [1,4,0,0,6,0,7,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step27966 : Forces 13 101 9 [1,4,8,0,6,0,7,2,0,0,0,3] [] Required := by
  refine priced 10002 [(1429,p 0x65954a4a04a4e44831458a41842082102),(1428,p 0xcaa99294063182108),(714,p 0x325294),(715,p 0x5294)] ?_
  decide +kernel

theorem step27967 : Forces 13 101 9 [1,4,0,8,6,0,7,2,0,0,0,3] [] Required := by
  refine priced 10001 [(69,p 0x65964c4a0624e549314498844818840c2),(139,p 0x65964c4a0624e54931449882c518828c2),(834,p 0x65964a4a0524e44831439882c518828c2),(625,p 0x2e5294),(2291,p 0x5ad6)] ?_
  decide +kernel

theorem step27968 : Forces 13 101 9 [1,4,0,0,6,8,7,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step27969 : Forces 13 101 9 [1,4,0,0,6,0,7,2,8,0,0,3] [] Required := by
  refine priced 10007 [(313,p 0x659314918a40c51ca94628f2c518828c2),(625,p 0x659314916a40a51c992628f2c518828c2),(1562,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step112520 : Forces 13 101 11 [1,4,0,0,6,0,7,2,0,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step112521 : Forces 13 101 11 [1,4,10,0,6,0,7,2,0,8,0,3] [] Required := by
  refine priced 10000 [(385,p 0x3262d464c4a0524e4c831468a41852082902),(1025,p 0x3262d454a4a04a4e44831458a41842082102),(128,p 0xc98b515292812939120c5162106)] ?_
  decide +kernel

theorem step112522 : Forces 13 101 11 [1,4,0,10,6,0,7,2,0,8,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step112523 : Forces 13 101 11 [1,4,0,0,6,10,7,2,0,8,0,3] [] Required := by
  refine priced 10005 [(320,p 0x3262d464c4a0624e312614929344818840c2),(91,p 0x3262d464c4a0624e31261492912c518828c2),(1142,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step112524 : Forces 13 101 11 [1,4,0,0,6,0,7,2,10,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180098 : Forces 13 101 12 [1,4,0,0,6,0,7,2,0,8,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268061 : Forces 13 101 13 [1,4,11,0,6,0,7,2,0,8,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step268062 : Forces 13 101 13 [1,4,11,12,6,0,7,2,0,8,10,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step268063 : Forces 13 101 13 [1,4,11,0,6,12,7,2,0,8,10,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step268064 : Forces 13 101 13 [1,4,11,0,6,0,7,2,12,8,10,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step180099 : Forces 13 101 12 [1,4,11,0,6,0,7,2,0,8,10,3] [] Required := by
  refine splitGap ?_ step268061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268062⟩, True.intro⟩, step268063⟩, True.intro⟩, True.intro⟩, step268064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180100 : Forces 13 101 12 [1,4,0,11,6,0,7,2,0,8,10,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step180101 : Forces 13 101 12 [1,4,0,0,6,11,7,2,0,8,10,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step180102 : Forces 13 101 12 [1,4,0,0,6,0,7,2,11,8,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step112525 : Forces 13 101 11 [1,4,0,0,6,0,7,2,0,8,10,3] [] Required := by
  refine splitGap ?_ step180098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180099⟩, step180100⟩, True.intro⟩, step180101⟩, True.intro⟩, True.intro⟩, step180102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59984 : Forces 13 101 10 [1,4,0,0,6,0,7,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step112520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112521⟩, step112522⟩, True.intro⟩, step112523⟩, True.intro⟩, True.intro⟩, step112524⟩, True.intro⟩, step112525⟩, True.intro⟩
  decide +kernel

theorem step27970 : Forces 13 101 9 [1,4,0,0,6,0,7,2,0,8,0,3] [] Required := by
  refine advance 6 8 ?_ step59984
  decide +kernel

theorem step112526 : Forces 13 101 11 [1,4,0,0,6,0,7,2,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268065 : Forces 13 101 13 [1,4,10,0,6,0,7,2,0,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step268066 : Forces 13 101 13 [1,4,10,12,6,0,7,2,0,0,8,3] [] Required := by
  refine priced 10003 [(571,p 0x1964c4a0524e4483143188),(858,p 0x1954a4a04a4e4483143188)] ?_
  decide +kernel

theorem step268067 : Forces 13 101 13 [1,4,10,0,6,12,7,2,0,0,8,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step268068 : Forces 13 101 13 [1,4,10,0,6,0,7,2,12,0,8,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step357599 : Forces 13 101 14 [1,4,10,0,6,0,7,2,0,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step357600 : Forces 13 101 14 [1,4,10,13,6,0,7,2,0,12,8,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step357601 : Forces 13 101 14 [1,4,10,0,6,13,7,2,0,12,8,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step357602 : Forces 13 101 14 [1,4,10,0,6,0,7,2,13,12,8,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step268069 : Forces 13 101 13 [1,4,10,0,6,0,7,2,0,12,8,3] [] Required := by
  refine splitGap ?_ step357599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357600⟩, True.intro⟩, step357601⟩, True.intro⟩, True.intro⟩, step357602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180103 : Forces 13 101 12 [1,4,10,0,6,0,7,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step268065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268066⟩, True.intro⟩, step268067⟩, True.intro⟩, True.intro⟩, step268068⟩, step268069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112527 : Forces 13 101 11 [1,4,10,0,6,0,7,2,0,0,8,3] [] Required := by
  refine advance 10 12 ?_ step180103
  decide +kernel

theorem step112528 : Forces 13 101 11 [1,4,0,10,6,0,7,2,0,0,8,3] [] Required := by
  refine priced 10001 [(741,p 0x1964c4a0524e4c831441882c518828c2),(370,p 0x1954a4a04a4e44831431882c518828c2),(741,p 0x5294)] ?_
  decide +kernel

theorem step112529 : Forces 13 101 11 [1,4,0,0,6,10,7,2,0,0,8,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112530 : Forces 13 101 11 [1,4,0,0,6,0,7,2,10,0,8,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step268070 : Forces 13 101 13 [1,4,0,0,6,0,7,2,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step357603 : Forces 13 101 14 [1,4,12,0,6,0,7,2,0,10,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408166 : Forces 13 101 15 [1,4,12,13,6,0,7,2,0,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408167 : Forces 13 101 15 [1,4,12,13,6,14,7,2,0,10,8,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step408168 : Forces 13 101 15 [1,4,12,13,6,0,7,2,14,10,8,3] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step357604 : Forces 13 101 14 [1,4,12,13,6,0,7,2,0,10,8,3] [] Required := by
  refine splitGap ?_ step408166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408167⟩, True.intro⟩, True.intro⟩, step408168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408169 : Forces 13 101 15 [1,4,12,0,6,13,7,2,0,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step408170 : Forces 13 101 15 [1,4,12,14,6,13,7,2,0,10,8,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step408171 : Forces 13 101 15 [1,4,12,0,6,13,7,2,14,10,8,3] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step357605 : Forces 13 101 14 [1,4,12,0,6,13,7,2,0,10,8,3] [] Required := by
  refine splitGap ?_ step408169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357606 : Forces 13 101 14 [1,4,12,0,6,0,7,2,13,10,8,3] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step268071 : Forces 13 101 13 [1,4,12,0,6,0,7,2,0,10,8,3] [] Required := by
  refine splitGap ?_ step357603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357604⟩, True.intro⟩, step357605⟩, True.intro⟩, True.intro⟩, step357606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268072 : Forces 13 101 13 [1,4,0,12,6,0,7,2,0,10,8,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step268073 : Forces 13 101 13 [1,4,0,0,6,12,7,2,0,10,8,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step268074 : Forces 13 101 13 [1,4,0,0,6,0,7,2,12,10,8,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step180104 : Forces 13 101 12 [1,4,0,0,6,0,7,2,0,10,8,3] [] Required := by
  refine splitGap ?_ step268070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268071⟩, step268072⟩, True.intro⟩, step268073⟩, True.intro⟩, True.intro⟩, step268074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112531 : Forces 13 101 11 [1,4,0,0,6,0,7,2,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step180104
  decide +kernel

theorem step59985 : Forces 13 101 10 [1,4,0,0,6,0,7,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step112526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112527⟩, step112528⟩, True.intro⟩, step112529⟩, True.intro⟩, True.intro⟩, step112530⟩, step112531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27971 : Forces 13 101 9 [1,4,0,0,6,0,7,2,0,0,8,3] [] Required := by
  refine advance 6 8 ?_ step59985
  decide +kernel

theorem step12764 : Forces 13 101 8 [1,4,0,0,6,0,7,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27966⟩, step27967⟩, True.intro⟩, step27968⟩, True.intro⟩, True.intro⟩, step27969⟩, step27970⟩, step27971⟩, True.intro⟩
  decide +kernel

theorem step12765 : Forces 13 101 8 [1,4,0,0,6,0,0,2,7,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step27972 : Forces 13 101 9 [1,4,0,0,6,0,0,2,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step59986 : Forces 13 101 10 [1,4,8,0,6,0,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step59987 : Forces 13 101 10 [1,4,8,9,6,0,0,2,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step112532 : Forces 13 101 11 [1,4,8,0,6,9,0,2,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112533 : Forces 13 101 11 [1,4,8,10,6,9,0,2,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112534 : Forces 13 101 11 [1,4,8,0,6,9,10,2,0,7,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step112535 : Forces 13 101 11 [1,4,8,0,6,9,0,2,10,7,0,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step112536 : Forces 13 101 11 [1,4,8,0,6,9,0,2,0,7,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step59988 : Forces 13 101 10 [1,4,8,0,6,9,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step112532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112533⟩, True.intro⟩, True.intro⟩, step112534⟩, True.intro⟩, step112535⟩, True.intro⟩, step112536⟩, True.intro⟩
  decide +kernel

theorem step59989 : Forces 13 101 10 [1,4,8,0,6,0,9,2,0,7,0,3] [] Required := by
  refine priced 10001 [(290,p 0x3262d464c4a0524e4c831468a41852082902),(435,p 0x3262d464b4a0524e44831468a41852082902),(579,p 0x3262d454a4a04a4e44831458a41842082102),(1160,p 0xc5ac318c)] ?_
  decide +kernel

theorem step59990 : Forces 13 101 10 [1,4,8,0,6,0,0,2,9,7,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step59991 : Forces 13 101 10 [1,4,8,0,6,0,0,2,0,7,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step27973 : Forces 13 101 9 [1,4,8,0,6,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step59986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59987⟩, True.intro⟩, step59988⟩, step59989⟩, True.intro⟩, step59990⟩, True.intro⟩, step59991⟩, True.intro⟩
  decide +kernel

theorem step27974 : Forces 13 101 9 [1,4,0,8,6,0,0,2,0,7,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step59992 : Forces 13 101 10 [1,4,0,0,6,8,0,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step59993 : Forces 13 101 10 [1,4,9,0,6,8,0,2,0,7,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step59994 : Forces 13 101 10 [1,4,0,9,6,8,0,2,0,7,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step59995 : Forces 13 101 10 [1,4,0,0,6,8,9,2,0,7,0,3] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544818840c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step59996 : Forces 13 101 10 [1,4,0,0,6,8,0,2,9,7,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step112537 : Forces 13 101 11 [1,4,0,0,6,8,0,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112538 : Forces 13 101 11 [1,4,10,0,6,8,0,2,0,7,9,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step112539 : Forces 13 101 11 [1,4,0,10,6,8,0,2,0,7,9,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step112540 : Forces 13 101 11 [1,4,0,0,6,8,10,2,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112541 : Forces 13 101 11 [1,4,0,0,6,8,0,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59997 : Forces 13 101 10 [1,4,0,0,6,8,0,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step112537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112538⟩, step112539⟩, True.intro⟩, True.intro⟩, step112540⟩, True.intro⟩, step112541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27975 : Forces 13 101 9 [1,4,0,0,6,8,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step59992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59993⟩, step59994⟩, True.intro⟩, True.intro⟩, step59995⟩, True.intro⟩, step59996⟩, True.intro⟩, step59997⟩, True.intro⟩
  decide +kernel

theorem step59998 : Forces 13 101 10 [1,4,0,0,6,0,8,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180105 : Forces 13 101 12 [1,4,9,0,6,0,8,2,0,7,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step180106 : Forces 13 101 12 [1,4,9,11,6,0,8,2,0,7,0,3] [] Required := by
  refine priced 10002 [(588,p 0x3262d464a4a0524e4483143988),(294,p 0x3262d454a4a0524e4483143988),(589,p 0x19316a2a5250292722398a)] ?_
  decide +kernel

theorem step180107 : Forces 13 101 12 [1,4,9,0,6,11,8,2,0,7,0,3] [] Required := by
  refine priced 25 [(4,p 0x64c5a8a94940949c58a41842082102),(1,p 0x64c5a8a94940949c2108)] ?_
  decide +kernel

theorem step180108 : Forces 13 101 12 [1,4,9,0,6,0,8,2,11,7,0,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step180109 : Forces 13 101 12 [1,4,9,0,6,0,8,2,0,7,11,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step112542 : Forces 13 101 11 [1,4,9,0,6,0,8,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step180105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180106⟩, True.intro⟩, step180107⟩, True.intro⟩, True.intro⟩, step180108⟩, True.intro⟩, step180109⟩, True.intro⟩
  decide +kernel

theorem step59999 : Forces 13 101 10 [1,4,9,0,6,0,8,2,0,7,0,3] [] Required := by
  refine advance 6 8 ?_ step112542
  decide +kernel

theorem step60000 : Forces 13 101 10 [1,4,0,9,6,0,8,2,0,7,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60001 : Forces 13 101 10 [1,4,0,0,6,9,8,2,0,7,0,3] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544818840c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step60002 : Forces 13 101 10 [1,4,0,0,6,0,8,2,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180110 : Forces 13 101 12 [1,4,0,0,6,0,8,2,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180111 : Forces 13 101 12 [1,4,11,0,6,0,8,2,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step357607 : Forces 13 101 14 [1,4,0,11,6,0,8,2,0,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357608 : Forces 13 101 14 [1,4,13,11,6,0,8,2,0,7,9,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step357609 : Forces 13 101 14 [1,4,0,11,6,13,8,2,0,7,9,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step357610 : Forces 13 101 14 [1,4,0,11,6,0,8,2,13,7,9,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268075 : Forces 13 101 13 [1,4,0,11,6,0,8,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step357607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357608⟩, True.intro⟩, True.intro⟩, step357609⟩, True.intro⟩, True.intro⟩, step357610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180112 : Forces 13 101 12 [1,4,0,11,6,0,8,2,0,7,9,3] [] Required := by
  refine advance 10 12 ?_ step268075
  decide +kernel

theorem step180113 : Forces 13 101 12 [1,4,0,0,6,11,8,2,0,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180114 : Forces 13 101 12 [1,4,0,0,6,0,8,2,11,7,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step112543 : Forces 13 101 11 [1,4,0,0,6,0,8,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step180110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180111⟩, step180112⟩, True.intro⟩, step180113⟩, True.intro⟩, True.intro⟩, step180114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60003 : Forces 13 101 10 [1,4,0,0,6,0,8,2,0,7,9,3] [] Required := by
  refine advance 6 8 ?_ step112543
  decide +kernel

theorem step27976 : Forces 13 101 9 [1,4,0,0,6,0,8,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step59998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59999⟩, step60000⟩, True.intro⟩, step60001⟩, True.intro⟩, True.intro⟩, step60002⟩, True.intro⟩, step60003⟩, True.intro⟩
  decide +kernel

theorem step27977 : Forces 13 101 9 [1,4,0,0,6,0,0,2,8,7,0,3] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60004 : Forces 13 101 10 [1,4,0,0,6,0,0,2,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60005 : Forces 13 101 10 [1,4,9,0,6,0,0,2,0,7,8,3] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step60006 : Forces 13 101 10 [1,4,0,9,6,0,0,2,0,7,8,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step60007 : Forces 13 101 10 [1,4,0,0,6,9,0,2,0,7,8,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step60008 : Forces 13 101 10 [1,4,0,0,6,0,9,2,0,7,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60009 : Forces 13 101 10 [1,4,0,0,6,0,0,2,9,7,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step27978 : Forces 13 101 9 [1,4,0,0,6,0,0,2,0,7,8,3] [] Required := by
  refine splitGap ?_ step60004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60005⟩, step60006⟩, True.intro⟩, step60007⟩, step60008⟩, True.intro⟩, step60009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12766 : Forces 13 101 8 [1,4,0,0,6,0,0,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step27972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27973⟩, step27974⟩, True.intro⟩, step27975⟩, step27976⟩, True.intro⟩, step27977⟩, True.intro⟩, step27978⟩, True.intro⟩
  decide +kernel

end Pure13L101
