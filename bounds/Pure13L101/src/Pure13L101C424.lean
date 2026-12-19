import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27979 : Forces 13 101 9 [1,4,0,0,6,0,0,2,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60010 : Forces 13 101 10 [1,4,8,0,6,0,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step60011 : Forces 13 101 10 [1,4,8,9,6,0,0,2,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step180115 : Forces 13 101 12 [1,4,8,0,6,9,0,2,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180116 : Forces 13 101 12 [1,4,8,11,6,9,0,2,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step180117 : Forces 13 101 12 [1,4,8,0,6,9,11,2,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step180118 : Forces 13 101 12 [1,4,8,0,6,9,0,2,11,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step408172 : Forces 13 101 15 [1,4,8,0,6,9,0,2,0,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408173 : Forces 13 101 15 [1,4,8,14,6,9,0,2,0,11,7,3] [] Required := by
  refine priced 10000 [(769,p 0x3262504c839841ca),(1539,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408174 : Forces 13 101 15 [1,4,8,0,6,9,14,2,0,11,7,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step408175 : Forces 13 101 15 [1,4,8,0,6,9,0,2,14,11,7,3] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step357611 : Forces 13 101 14 [1,4,8,0,6,9,0,2,0,11,7,3] [] Required := by
  refine splitGap ?_ step408172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408173⟩, True.intro⟩, True.intro⟩, step408174⟩, True.intro⟩, step408175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268076 : Forces 13 101 13 [1,4,8,0,6,9,0,2,0,11,7,3] [] Required := by
  refine advance 0 3 ?_ step357611
  decide +kernel

theorem step180119 : Forces 13 101 12 [1,4,8,0,6,9,0,2,0,11,7,3] [] Required := by
  refine advance 1 3 ?_ step268076
  decide +kernel

theorem step112544 : Forces 13 101 11 [1,4,8,0,6,9,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step180115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180116⟩, True.intro⟩, True.intro⟩, step180117⟩, True.intro⟩, step180118⟩, step180119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60012 : Forces 13 101 10 [1,4,8,0,6,9,0,2,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step112544
  decide +kernel

theorem step60013 : Forces 13 101 10 [1,4,8,0,6,0,9,2,0,0,7,3] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step60014 : Forces 13 101 10 [1,4,8,0,6,0,0,2,9,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0x19314918a4174c931478c41852082902),(334,p 0x19314918a4154c931468c41852082902),(333,p 0x19314918a4134c831468a41852082902),(333,p 0x318c)] ?_
  decide +kernel

theorem step60015 : Forces 13 101 10 [1,4,8,0,6,0,0,2,0,9,7,3] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step27980 : Forces 13 101 9 [1,4,8,0,6,0,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60011⟩, True.intro⟩, step60012⟩, step60013⟩, True.intro⟩, step60014⟩, step60015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27981 : Forces 13 101 9 [1,4,0,8,6,0,0,2,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step60016 : Forces 13 101 10 [1,4,0,0,6,8,0,2,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60017 : Forces 13 101 10 [1,4,9,0,6,8,0,2,0,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step60018 : Forces 13 101 10 [1,4,0,9,6,8,0,2,0,0,7,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step60019 : Forces 13 101 10 [1,4,0,0,6,8,9,2,0,0,7,3] [] Required := by
  refine priced 4998 [(111,p 0x1964c4a0624e312616929344818840c2),(111,p 0x1964c4a0624e292612929134618830c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step60020 : Forces 13 101 10 [1,4,0,0,6,8,0,2,9,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0x19314918a41724e612728f34518828c2),(334,p 0x19314918a41524e612728d34518828c2),(333,p 0x19314918a41324e610728d2c518828c2),(333,p 0x18c6)] ?_
  decide +kernel

theorem step180120 : Forces 13 101 12 [1,4,0,0,6,8,0,2,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180121 : Forces 13 101 12 [1,4,11,0,6,8,0,2,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step268077 : Forces 13 101 13 [1,4,0,11,6,8,0,2,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268078 : Forces 13 101 13 [1,4,12,11,6,8,0,2,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step268079 : Forces 13 101 13 [1,4,0,11,6,8,12,2,0,9,7,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step268080 : Forces 13 101 13 [1,4,0,11,6,8,0,2,12,9,7,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step180122 : Forces 13 101 12 [1,4,0,11,6,8,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step268077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268079⟩, True.intro⟩, step268080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180123 : Forces 13 101 12 [1,4,0,0,6,8,11,2,0,9,7,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180124 : Forces 13 101 12 [1,4,0,0,6,8,0,2,11,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step112545 : Forces 13 101 11 [1,4,0,0,6,8,0,2,0,9,7,3] [] Required := by
  refine splitGap ?_ step180120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180121⟩, step180122⟩, True.intro⟩, True.intro⟩, step180123⟩, True.intro⟩, step180124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60021 : Forces 13 101 10 [1,4,0,0,6,8,0,2,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step112545
  decide +kernel

theorem step27982 : Forces 13 101 9 [1,4,0,0,6,8,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step60016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60017⟩, step60018⟩, True.intro⟩, True.intro⟩, step60019⟩, True.intro⟩, step60020⟩, step60021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27983 : Forces 13 101 9 [1,4,0,0,6,0,8,2,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27984 : Forces 13 101 9 [1,4,0,0,6,0,0,2,8,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step60022 : Forces 13 101 10 [1,4,0,0,6,0,0,2,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60023 : Forces 13 101 10 [1,4,9,0,6,0,0,2,0,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step60024 : Forces 13 101 10 [1,4,0,9,6,0,0,2,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step60025 : Forces 13 101 10 [1,4,0,0,6,9,0,2,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step268081 : Forces 13 101 13 [1,4,0,0,6,0,9,2,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step357612 : Forces 13 101 14 [1,4,12,0,6,0,9,2,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408176 : Forces 13 101 15 [1,4,12,13,6,0,9,2,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408177 : Forces 13 101 15 [1,4,12,13,6,14,9,2,0,8,7,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step408178 : Forces 13 101 15 [1,4,12,13,6,0,9,2,14,8,7,3] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step357613 : Forces 13 101 14 [1,4,12,13,6,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step408176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408177⟩, True.intro⟩, True.intro⟩, step408178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408179 : Forces 13 101 15 [1,4,12,0,6,13,9,2,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step408180 : Forces 13 101 15 [1,4,12,14,6,13,9,2,0,8,7,3] [] Required := by
  refine collision 1 4 4 8 30 ?_
  decide +kernel

theorem step408181 : Forces 13 101 15 [1,4,12,0,6,13,9,2,14,8,7,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step357614 : Forces 13 101 14 [1,4,12,0,6,13,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step408179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357615 : Forces 13 101 14 [1,4,12,0,6,0,9,2,13,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268082 : Forces 13 101 13 [1,4,12,0,6,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step357612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357613⟩, True.intro⟩, step357614⟩, True.intro⟩, True.intro⟩, step357615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268083 : Forces 13 101 13 [1,4,0,12,6,0,9,2,0,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step268084 : Forces 13 101 13 [1,4,0,0,6,12,9,2,0,8,7,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step268085 : Forces 13 101 13 [1,4,0,0,6,0,9,2,12,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step180125 : Forces 13 101 12 [1,4,0,0,6,0,9,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step268081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268082⟩, step268083⟩, True.intro⟩, step268084⟩, True.intro⟩, True.intro⟩, step268085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112546 : Forces 13 101 11 [1,4,0,0,6,0,9,2,0,8,7,3] [] Required := by
  refine advance 6 8 ?_ step180125
  decide +kernel

theorem step60026 : Forces 13 101 10 [1,4,0,0,6,0,9,2,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step112546
  decide +kernel

theorem step60027 : Forces 13 101 10 [1,4,0,0,6,0,0,2,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step27985 : Forces 13 101 9 [1,4,0,0,6,0,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step60022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60023⟩, step60024⟩, True.intro⟩, step60025⟩, step60026⟩, True.intro⟩, step60027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12767 : Forces 13 101 8 [1,4,0,0,6,0,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step27979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27980⟩, step27981⟩, True.intro⟩, step27982⟩, step27983⟩, True.intro⟩, step27984⟩, step27985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12768 : Forces 13 101 8 [1,4,0,0,0,6,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27986 : Forces 13 101 9 [1,4,7,0,0,6,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step27987 : Forces 13 101 9 [1,4,7,8,0,6,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step60028 : Forces 13 101 10 [1,4,7,0,8,6,0,2,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step60029 : Forces 13 101 10 [1,4,7,9,8,6,0,2,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step60030 : Forces 13 101 10 [1,4,7,0,8,6,9,2,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step60031 : Forces 13 101 10 [1,4,7,0,8,6,0,2,9,0,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step112547 : Forces 13 101 11 [1,4,7,0,8,6,0,2,0,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112548 : Forces 13 101 11 [1,4,7,10,8,6,0,2,0,9,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112549 : Forces 13 101 11 [1,4,7,0,8,6,10,2,0,9,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112550 : Forces 13 101 11 [1,4,7,0,8,6,0,2,10,9,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step433857 : Forces 13 101 16 [1,4,7,0,8,6,0,2,0,9,10,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433858 : Forces 13 101 16 [1,4,7,15,8,6,0,2,0,9,10,3] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step445096 : Forces 13 101 17 [1,4,7,0,8,6,15,2,0,9,10,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445097 : Forces 13 101 17 [1,4,7,16,8,6,15,2,0,9,10,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step445098 : Forces 13 101 17 [1,4,7,0,8,6,15,2,16,9,10,3] [] Required := by
  refine priced 9998 [(769,p 0x68c41852082902),(2308,p 0x2108)] ?_
  decide +kernel

theorem step433859 : Forces 13 101 16 [1,4,7,0,8,6,15,2,0,9,10,3] [] Required := by
  refine splitGap ?_ step445096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433860 : Forces 13 101 16 [1,4,7,0,8,6,0,2,15,9,10,3] [] Required := by
  refine priced 10004 [(667,p 0xa92730839468c41862083102),(2000,p 0x839c2108)] ?_
  decide +kernel

theorem step408182 : Forces 13 101 15 [1,4,7,0,8,6,0,2,0,9,10,3] [] Required := by
  refine splitGap ?_ step433857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433858⟩, True.intro⟩, True.intro⟩, step433859⟩, True.intro⟩, step433860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357616 : Forces 13 101 14 [1,4,7,0,8,6,0,2,0,9,10,3] [] Required := by
  refine advance 4 6 ?_ step408182
  decide +kernel

theorem step268086 : Forces 13 101 13 [1,4,7,0,8,6,0,2,0,9,10,3] [] Required := by
  refine advance 10 12 ?_ step357616
  decide +kernel

theorem step180126 : Forces 13 101 12 [1,4,7,0,8,6,0,2,0,9,10,3] [] Required := by
  refine advance 0 3 ?_ step268086
  decide +kernel

theorem step112551 : Forces 13 101 11 [1,4,7,0,8,6,0,2,0,9,10,3] [] Required := by
  refine advance 1 3 ?_ step180126
  decide +kernel

theorem step60032 : Forces 13 101 10 [1,4,7,0,8,6,0,2,0,9,0,3] [] Required := by
  refine splitGap ?_ step112547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112548⟩, True.intro⟩, True.intro⟩, step112549⟩, True.intro⟩, step112550⟩, True.intro⟩, step112551⟩, True.intro⟩
  decide +kernel

theorem step60033 : Forces 13 101 10 [1,4,7,0,8,6,0,2,0,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27988 : Forces 13 101 9 [1,4,7,0,8,6,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step60028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60029⟩, True.intro⟩, True.intro⟩, step60030⟩, True.intro⟩, step60031⟩, step60032⟩, step60033⟩, True.intro⟩
  decide +kernel

theorem step27989 : Forces 13 101 9 [1,4,7,0,0,6,8,2,0,0,0,3] [] Required := by
  refine priced 8 [(1,p 0x65954a4a04a4e25262258841842082102),(1,p 0x1965325281a2908)] ?_
  decide +kernel

theorem step27990 : Forces 13 101 9 [1,4,7,0,0,6,0,2,8,0,0,3] [] Required := by
  refine priced 9997 [(511,p 0x659314918a41524e62668c41862083102),(341,p 0x659314918a41524e62268a41842082102),(284,p 0x659294914a41324e61a58841842082102),(57,p 0x32529420e71a2108)] ?_
  decide +kernel

theorem step60034 : Forces 13 101 10 [1,4,7,0,0,6,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60035 : Forces 13 101 10 [1,4,7,9,0,6,0,2,0,8,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step112552 : Forces 13 101 11 [1,4,7,0,9,6,0,2,0,8,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step112553 : Forces 13 101 11 [1,4,7,10,9,6,0,2,0,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step112554 : Forces 13 101 11 [1,4,7,0,9,6,10,2,0,8,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112555 : Forces 13 101 11 [1,4,7,0,9,6,0,2,10,8,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step408183 : Forces 13 101 15 [1,4,7,0,9,6,0,2,0,8,10,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408184 : Forces 13 101 15 [1,4,7,14,9,6,0,2,0,8,10,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step408185 : Forces 13 101 15 [1,4,7,0,9,6,14,2,0,8,10,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step408186 : Forces 13 101 15 [1,4,7,0,9,6,0,2,14,8,10,3] [] Required := by
  refine priced 11 [(1,p 0xa92730839468c41852082902),(1,p 0x839c2108)] ?_
  decide +kernel

theorem step357617 : Forces 13 101 14 [1,4,7,0,9,6,0,2,0,8,10,3] [] Required := by
  refine splitGap ?_ step408183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408184⟩, True.intro⟩, True.intro⟩, step408185⟩, True.intro⟩, step408186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268087 : Forces 13 101 13 [1,4,7,0,9,6,0,2,0,8,10,3] [] Required := by
  refine advance 10 12 ?_ step357617
  decide +kernel

theorem step180127 : Forces 13 101 12 [1,4,7,0,9,6,0,2,0,8,10,3] [] Required := by
  refine advance 0 3 ?_ step268087
  decide +kernel

theorem step112556 : Forces 13 101 11 [1,4,7,0,9,6,0,2,0,8,10,3] [] Required := by
  refine advance 1 3 ?_ step180127
  decide +kernel

theorem step60036 : Forces 13 101 10 [1,4,7,0,9,6,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step112552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112553⟩, True.intro⟩, True.intro⟩, step112554⟩, True.intro⟩, step112555⟩, True.intro⟩, step112556⟩, True.intro⟩
  decide +kernel

theorem step60037 : Forces 13 101 10 [1,4,7,0,0,6,9,2,0,8,0,3] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step60038 : Forces 13 101 10 [1,4,7,0,0,6,0,2,9,8,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step60039 : Forces 13 101 10 [1,4,7,0,0,6,0,2,0,8,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27991 : Forces 13 101 9 [1,4,7,0,0,6,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step60034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60035⟩, step60036⟩, True.intro⟩, step60037⟩, True.intro⟩, step60038⟩, True.intro⟩, step60039⟩, True.intro⟩
  decide +kernel

theorem step27992 : Forces 13 101 9 [1,4,7,0,0,6,0,2,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12769 : Forces 13 101 8 [1,4,7,0,0,6,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27987⟩, step27988⟩, True.intro⟩, step27989⟩, True.intro⟩, step27990⟩, step27991⟩, step27992⟩, True.intro⟩
  decide +kernel

theorem step27993 : Forces 13 101 9 [1,4,0,7,0,6,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step27994 : Forces 13 101 9 [1,4,8,7,0,6,0,2,0,0,0,3] [] Required := by
  refine priced 10003 [(67,p 0x65964c4a0a92731120a40c51862883142),(269,p 0x65964c4a0992730d18a40c51852882942),(738,p 0x1965529282649cc3462902946),(1074,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step27995 : Forces 13 101 9 [1,4,0,7,8,6,0,2,0,0,0,3] [] Required := by
  refine priced 9997 [(500,p 0x65964c4a0b94730939441c834618830c2),(333,p 0x65964c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step27996 : Forces 13 101 9 [1,4,0,7,0,6,8,2,0,0,0,3] [] Required := by
  refine priced 10005 [(455,p 0x65964c4a0524e292622414834518828c2),(909,p 0x32caa525025271e314824418820c2),(454,p 0x2e5294)] ?_
  decide +kernel

theorem step27997 : Forces 13 101 9 [1,4,0,7,0,6,0,2,8,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0x659314918a41524e622394834518828c2),(370,p 0x659314918a41524e62231482c518828c2),(185,p 0x657294914a41324e61a294824418820c2)] ?_
  decide +kernel

theorem step60040 : Forces 13 101 10 [1,4,0,7,0,6,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60041 : Forces 13 101 10 [1,4,9,7,0,6,0,2,0,8,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60042 : Forces 13 101 10 [1,4,0,7,9,6,0,2,0,8,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60043 : Forces 13 101 10 [1,4,0,7,0,6,9,2,0,8,0,3] [] Required := by
  refine priced 10002 [(192,p 0x3262d464c4a05a4e292622414834618830c2),(193,p 0x3262d464c4a0524e292622414834618830c2),(192,p 0x3262d464c4a0524e292622414834518828c2),(577,p 0x19316a2a525025271a314824418820c2)] ?_
  decide +kernel

theorem step60044 : Forces 13 101 10 [1,4,0,7,0,6,0,2,9,8,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step112557 : Forces 13 101 11 [1,4,0,7,0,6,0,2,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112558 : Forces 13 101 11 [1,4,10,7,0,6,0,2,0,8,9,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step112559 : Forces 13 101 11 [1,4,0,7,10,6,0,2,0,8,9,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step112560 : Forces 13 101 11 [1,4,0,7,0,6,10,2,0,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112561 : Forces 13 101 11 [1,4,0,7,0,6,0,2,10,8,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60045 : Forces 13 101 10 [1,4,0,7,0,6,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step112557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112558⟩, True.intro⟩, step112559⟩, True.intro⟩, step112560⟩, True.intro⟩, step112561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27998 : Forces 13 101 9 [1,4,0,7,0,6,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step60040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60041⟩, True.intro⟩, step60042⟩, True.intro⟩, step60043⟩, True.intro⟩, step60044⟩, True.intro⟩, step60045⟩, True.intro⟩
  decide +kernel

theorem step60046 : Forces 13 101 10 [1,4,0,7,0,6,0,2,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60047 : Forces 13 101 10 [1,4,9,7,0,6,0,2,0,0,8,3] [] Required := by
  refine priced 10002 [(426,p 0x1964c4a0992731118a40c51852882942),(212,p 0x6572d282641cc3462902946),(1277,p 0x3299294111ce61a2948),(851,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step60048 : Forces 13 101 10 [1,4,0,7,9,6,0,2,0,0,8,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step60049 : Forces 13 101 10 [1,4,0,7,0,6,9,2,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60050 : Forces 13 101 10 [1,4,0,7,0,6,0,2,9,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step112562 : Forces 13 101 11 [1,4,0,7,0,6,0,2,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112563 : Forces 13 101 11 [1,4,10,7,0,6,0,2,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step112564 : Forces 13 101 11 [1,4,0,7,10,6,0,2,0,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step357618 : Forces 13 101 14 [1,4,0,7,0,6,10,2,0,9,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357619 : Forces 13 101 14 [1,4,13,7,0,6,10,2,0,9,8,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step357620 : Forces 13 101 14 [1,4,0,7,13,6,10,2,0,9,8,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step357621 : Forces 13 101 14 [1,4,0,7,0,6,10,2,13,9,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step268088 : Forces 13 101 13 [1,4,0,7,0,6,10,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step357618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357619⟩, True.intro⟩, step357620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180128 : Forces 13 101 12 [1,4,0,7,0,6,10,2,0,9,8,3] [] Required := by
  refine advance 6 8 ?_ step268088
  decide +kernel

theorem step112565 : Forces 13 101 11 [1,4,0,7,0,6,10,2,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step180128
  decide +kernel

theorem step112566 : Forces 13 101 11 [1,4,0,7,0,6,0,2,10,9,8,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step60051 : Forces 13 101 10 [1,4,0,7,0,6,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step112562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112563⟩, True.intro⟩, step112564⟩, True.intro⟩, step112565⟩, True.intro⟩, step112566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27999 : Forces 13 101 9 [1,4,0,7,0,6,0,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step60046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60047⟩, True.intro⟩, step60048⟩, True.intro⟩, step60049⟩, True.intro⟩, step60050⟩, step60051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12770 : Forces 13 101 8 [1,4,0,7,0,6,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step27993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27994⟩, True.intro⟩, step27995⟩, True.intro⟩, step27996⟩, True.intro⟩, step27997⟩, step27998⟩, step27999⟩, True.intro⟩
  decide +kernel

theorem step28000 : Forces 13 101 9 [1,4,0,0,7,6,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step28001 : Forces 13 101 9 [1,4,8,0,7,6,0,2,0,0,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step28002 : Forces 13 101 9 [1,4,0,8,7,6,0,2,0,0,0,3] [] Required := by
  refine priced 9997 [(500,p 0x65964c4a0b94730939441c834618830c2),(333,p 0x65964c4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step28003 : Forces 13 101 9 [1,4,0,0,7,6,8,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step28004 : Forces 13 101 9 [1,4,0,0,7,6,0,2,8,0,0,3] [] Required := by
  refine priced 10000 [(318,p 0x659314918a41528e612729134618830c2),(186,p 0x659314918a41528e612728d34518828c2),(239,p 0x659314918a41524e610728d34518828c2),(185,p 0x659314918a41524e610728d2c418820c2),(213,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step60052 : Forces 13 101 10 [1,4,0,0,7,6,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60053 : Forces 13 101 10 [1,4,9,0,7,6,0,2,0,8,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step60054 : Forces 13 101 10 [1,4,0,9,7,6,0,2,0,8,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60055 : Forces 13 101 10 [1,4,0,0,7,6,9,2,0,8,0,3] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544818840c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step60056 : Forces 13 101 10 [1,4,0,0,7,6,0,2,9,8,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step112567 : Forces 13 101 11 [1,4,0,0,7,6,0,2,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180129 : Forces 13 101 12 [1,4,10,0,7,6,0,2,0,8,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step180130 : Forces 13 101 12 [1,4,10,11,7,6,0,2,0,8,9,3] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step180131 : Forces 13 101 12 [1,4,10,0,7,6,11,2,0,8,9,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step180132 : Forces 13 101 12 [1,4,10,0,7,6,0,2,11,8,9,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step112568 : Forces 13 101 11 [1,4,10,0,7,6,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step180129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180130⟩, True.intro⟩, True.intro⟩, step180131⟩, True.intro⟩, step180132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112569 : Forces 13 101 11 [1,4,0,10,7,6,0,2,0,8,9,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step112570 : Forces 13 101 11 [1,4,0,0,7,6,10,2,0,8,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112571 : Forces 13 101 11 [1,4,0,0,7,6,0,2,10,8,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60057 : Forces 13 101 10 [1,4,0,0,7,6,0,2,0,8,9,3] [] Required := by
  refine splitGap ?_ step112567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112568⟩, step112569⟩, True.intro⟩, True.intro⟩, step112570⟩, True.intro⟩, step112571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28005 : Forces 13 101 9 [1,4,0,0,7,6,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step60052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60053⟩, step60054⟩, True.intro⟩, True.intro⟩, step60055⟩, True.intro⟩, step60056⟩, True.intro⟩, step60057⟩, True.intro⟩
  decide +kernel

theorem step60058 : Forces 13 101 10 [1,4,0,0,7,6,0,2,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60059 : Forces 13 101 10 [1,4,9,0,7,6,0,2,0,0,8,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step60060 : Forces 13 101 10 [1,4,0,9,7,6,0,2,0,0,8,3] [] Required := by
  refine priced 9999 [(143,p 0x1964c4a0c94730939441c834618830c2),(571,p 0x1964c4a0a92730839441c834618830c2),(143,p 0x1964c4a0a92730839441c834518828c2),(1000,p 0x5294)] ?_
  decide +kernel

theorem step60061 : Forces 13 101 10 [1,4,0,0,7,6,9,2,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60062 : Forces 13 101 10 [1,4,0,0,7,6,0,2,9,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step112572 : Forces 13 101 11 [1,4,0,0,7,6,0,2,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step268089 : Forces 13 101 13 [1,4,10,0,7,6,0,2,0,9,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step268090 : Forces 13 101 13 [1,4,10,12,7,6,0,2,0,9,8,3] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c8),(834,p 0x64c4a0990730839441c8)] ?_
  decide +kernel

theorem step268091 : Forces 13 101 13 [1,4,10,0,7,6,12,2,0,9,8,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step268092 : Forces 13 101 13 [1,4,10,0,7,6,0,2,12,9,8,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step180133 : Forces 13 101 12 [1,4,10,0,7,6,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step268089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268090⟩, True.intro⟩, True.intro⟩, step268091⟩, True.intro⟩, step268092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112573 : Forces 13 101 11 [1,4,10,0,7,6,0,2,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step180133
  decide +kernel

theorem step112574 : Forces 13 101 11 [1,4,0,10,7,6,0,2,0,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step112575 : Forces 13 101 11 [1,4,0,0,7,6,10,2,0,9,8,3] [] Required := by
  refine priced 9993 [(169,p 0x64c4a0624e312614929344818840c2),(339,p 0x64c4a05a4e252612929134518828c2),(1187,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step112576 : Forces 13 101 11 [1,4,0,0,7,6,0,2,10,9,8,3] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step60063 : Forces 13 101 10 [1,4,0,0,7,6,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step112572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112573⟩, step112574⟩, True.intro⟩, True.intro⟩, step112575⟩, True.intro⟩, step112576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28006 : Forces 13 101 9 [1,4,0,0,7,6,0,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step60058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60059⟩, step60060⟩, True.intro⟩, True.intro⟩, step60061⟩, True.intro⟩, step60062⟩, step60063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12771 : Forces 13 101 8 [1,4,0,0,7,6,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step28000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28001⟩, step28002⟩, True.intro⟩, True.intro⟩, step28003⟩, True.intro⟩, step28004⟩, step28005⟩, step28006⟩, True.intro⟩
  decide +kernel

theorem step12772 : Forces 13 101 8 [1,4,0,0,0,6,7,2,0,0,0,3] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step12773 : Forces 13 101 8 [1,4,0,0,0,6,0,2,7,0,0,3] [] Required := by
  refine priced 10000 [(106,p 0xcb2629231482a51cc4d134618830c2),(476,p 0xcb2629231482a49cc44d34518828c2),(476,p 0xcb262922d482649cc44d2c418820c2),(53,p 0xcb2529229482649cc34d24418820c2),(106,p 0xc5ac41ce2c91c318818c2)] ?_
  decide +kernel

end Pure13L101
