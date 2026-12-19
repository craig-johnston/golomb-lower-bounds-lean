import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72432 : Forces 13 101 10 [1,3,0,0,7,0,0,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step72433 : Forces 13 101 10 [1,3,9,0,7,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step72434 : Forces 13 101 10 [1,3,0,9,7,0,0,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step72435 : Forces 13 101 10 [1,3,0,0,7,9,0,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step131278 : Forces 13 101 11 [1,3,0,0,7,0,9,0,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131279 : Forces 13 101 11 [1,3,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step296936 : Forces 13 101 13 [1,3,0,10,7,0,9,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296937 : Forces 13 101 13 [1,3,12,10,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step296938 : Forces 13 101 13 [1,3,0,10,7,12,9,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step416594 : Forces 13 101 15 [1,3,0,10,7,0,9,12,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416595 : Forces 13 101 15 [1,3,14,10,7,0,9,12,0,5,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step416596 : Forces 13 101 15 [1,3,0,10,7,14,9,12,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step437494 : Forces 13 101 16 [1,3,0,10,7,0,9,12,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437495 : Forces 13 101 16 [1,3,15,10,7,0,9,12,14,5,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step437496 : Forces 13 101 16 [1,3,0,10,7,15,9,12,14,5,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step416597 : Forces 13 101 15 [1,3,0,10,7,0,9,12,14,5,6,2] [] Required := by
  refine splitGap ?_ step437494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437495⟩, True.intro⟩, True.intro⟩, step437496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374112 : Forces 13 101 14 [1,3,0,10,7,0,9,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step416594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416595⟩, True.intro⟩, True.intro⟩, step416596⟩, True.intro⟩, True.intro⟩, step416597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296939 : Forces 13 101 13 [1,3,0,10,7,0,9,12,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374112
  decide +kernel

theorem step296940 : Forces 13 101 13 [1,3,0,10,7,0,9,0,12,5,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206005 : Forces 13 101 12 [1,3,0,10,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296937⟩, True.intro⟩, True.intro⟩, step296938⟩, True.intro⟩, step296939⟩, step296940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131280 : Forces 13 101 11 [1,3,0,10,7,0,9,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206005
  decide +kernel

theorem step131281 : Forces 13 101 11 [1,3,0,0,7,10,9,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step296941 : Forces 13 101 13 [1,3,0,0,7,0,9,10,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step296942 : Forces 13 101 13 [1,3,12,0,7,0,9,10,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182908)] ?_
  decide +kernel

theorem step296943 : Forces 13 101 13 [1,3,0,12,7,0,9,10,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296944 : Forces 13 101 13 [1,3,0,0,7,12,9,10,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step296945 : Forces 13 101 13 [1,3,0,0,7,0,9,10,12,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step206006 : Forces 13 101 12 [1,3,0,0,7,0,9,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step296941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296942⟩, step296943⟩, True.intro⟩, step296944⟩, True.intro⟩, True.intro⟩, step296945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131282 : Forces 13 101 11 [1,3,0,0,7,0,9,10,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206006
  decide +kernel

theorem step131283 : Forces 13 101 11 [1,3,0,0,7,0,9,0,10,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step72436 : Forces 13 101 10 [1,3,0,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step131278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131279⟩, step131280⟩, True.intro⟩, step131281⟩, True.intro⟩, step131282⟩, step131283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131284 : Forces 13 101 11 [1,3,0,0,7,0,0,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step131285 : Forces 13 101 11 [1,3,10,0,7,0,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step296946 : Forces 13 101 13 [1,3,0,10,7,0,0,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step296947 : Forces 13 101 13 [1,3,12,10,7,0,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step416598 : Forces 13 101 15 [1,3,0,10,7,12,0,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step416599 : Forces 13 101 15 [1,3,14,10,7,12,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step437497 : Forces 13 101 16 [1,3,0,10,7,12,14,9,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437498 : Forces 13 101 16 [1,3,15,10,7,12,14,9,0,5,6,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step437499 : Forces 13 101 16 [1,3,0,10,7,12,14,9,15,5,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step416600 : Forces 13 101 15 [1,3,0,10,7,12,14,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step437497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416601 : Forces 13 101 15 [1,3,0,10,7,12,0,9,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step374113 : Forces 13 101 14 [1,3,0,10,7,12,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416600⟩, True.intro⟩, step416601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296948 : Forces 13 101 13 [1,3,0,10,7,12,0,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374113
  decide +kernel

theorem step416602 : Forces 13 101 15 [1,3,0,10,7,0,12,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416603 : Forces 13 101 15 [1,3,14,10,7,0,12,9,0,5,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step416604 : Forces 13 101 15 [1,3,0,10,7,14,12,9,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step437500 : Forces 13 101 16 [1,3,0,10,7,0,12,9,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437501 : Forces 13 101 16 [1,3,15,10,7,0,12,9,14,5,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step437502 : Forces 13 101 16 [1,3,0,10,7,15,12,9,14,5,6,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step416605 : Forces 13 101 15 [1,3,0,10,7,0,12,9,14,5,6,2] [] Required := by
  refine splitGap ?_ step437500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437501⟩, True.intro⟩, True.intro⟩, step437502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374114 : Forces 13 101 14 [1,3,0,10,7,0,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416603⟩, True.intro⟩, True.intro⟩, step416604⟩, True.intro⟩, True.intro⟩, step416605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296949 : Forces 13 101 13 [1,3,0,10,7,0,12,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374114
  decide +kernel

theorem step296950 : Forces 13 101 13 [1,3,0,10,7,0,0,9,12,5,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step206007 : Forces 13 101 12 [1,3,0,10,7,0,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296947⟩, True.intro⟩, True.intro⟩, step296948⟩, step296949⟩, True.intro⟩, step296950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131286 : Forces 13 101 11 [1,3,0,10,7,0,0,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206007
  decide +kernel

theorem step296951 : Forces 13 101 13 [1,3,0,0,7,10,0,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step296952 : Forces 13 101 13 [1,3,12,0,7,10,0,9,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2908)] ?_
  decide +kernel

theorem step416606 : Forces 13 101 15 [1,3,0,12,7,10,0,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step416607 : Forces 13 101 15 [1,3,14,12,7,10,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step437503 : Forces 13 101 16 [1,3,0,12,7,10,14,9,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437504 : Forces 13 101 16 [1,3,15,12,7,10,14,9,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step437505 : Forces 13 101 16 [1,3,0,12,7,10,14,9,15,5,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step416608 : Forces 13 101 15 [1,3,0,12,7,10,14,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step437503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416609 : Forces 13 101 15 [1,3,0,12,7,10,0,9,14,5,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step374115 : Forces 13 101 14 [1,3,0,12,7,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416608⟩, True.intro⟩, step416609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296953 : Forces 13 101 13 [1,3,0,12,7,10,0,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374115
  decide +kernel

theorem step416610 : Forces 13 101 15 [1,3,0,0,7,10,12,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step416611 : Forces 13 101 15 [1,3,14,0,7,10,12,9,0,5,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step416612 : Forces 13 101 15 [1,3,0,14,7,10,12,9,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step416613 : Forces 13 101 15 [1,3,0,0,7,10,12,9,14,5,6,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step374116 : Forces 13 101 14 [1,3,0,0,7,10,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416611⟩, step416612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296954 : Forces 13 101 13 [1,3,0,0,7,10,12,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374116
  decide +kernel

theorem step296955 : Forces 13 101 13 [1,3,0,0,7,10,0,9,12,5,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step206008 : Forces 13 101 12 [1,3,0,0,7,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296952⟩, step296953⟩, True.intro⟩, True.intro⟩, step296954⟩, True.intro⟩, step296955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131287 : Forces 13 101 11 [1,3,0,0,7,10,0,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206008
  decide +kernel

theorem step296956 : Forces 13 101 13 [1,3,0,0,7,0,10,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step296957 : Forces 13 101 13 [1,3,12,0,7,0,10,9,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182908)] ?_
  decide +kernel

theorem step296958 : Forces 13 101 13 [1,3,0,12,7,0,10,9,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296959 : Forces 13 101 13 [1,3,0,0,7,12,10,9,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step296960 : Forces 13 101 13 [1,3,0,0,7,0,10,9,12,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step206009 : Forces 13 101 12 [1,3,0,0,7,0,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296957⟩, step296958⟩, True.intro⟩, step296959⟩, True.intro⟩, True.intro⟩, step296960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131288 : Forces 13 101 11 [1,3,0,0,7,0,10,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206009
  decide +kernel

theorem step131289 : Forces 13 101 11 [1,3,0,0,7,0,0,9,10,5,6,2] [] Required := by
  refine priced 9999 [(588,p 0x2a890628f2c518820c2),(588,p 0x2288e628d24418820c2),(589,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step72437 : Forces 13 101 10 [1,3,0,0,7,0,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step131284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131285⟩, step131286⟩, True.intro⟩, step131287⟩, step131288⟩, True.intro⟩, step131289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72438 : Forces 13 101 10 [1,3,0,0,7,0,0,0,9,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33628 : Forces 13 101 9 [1,3,0,0,7,0,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step72432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72433⟩, step72434⟩, True.intro⟩, step72435⟩, step72436⟩, step72437⟩, step72438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14758 : Forces 13 101 8 [1,3,0,0,7,0,0,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step33628
  decide +kernel

theorem step72439 : Forces 13 101 10 [1,3,0,0,0,7,0,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72440 : Forces 13 101 10 [1,3,9,0,0,7,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step131290 : Forces 13 101 11 [1,3,0,9,0,7,0,0,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step131291 : Forces 13 101 11 [1,3,10,9,0,7,0,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step131292 : Forces 13 101 11 [1,3,0,9,10,7,0,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a89e39cc1c318818c2),(3334,p 0x9a239ce),(3333,p 0x4210)] ?_
  decide +kernel

theorem step296961 : Forces 13 101 13 [1,3,0,9,0,7,10,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step296962 : Forces 13 101 13 [1,3,12,9,0,7,10,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420294a)] ?_
  decide +kernel

theorem step296963 : Forces 13 101 13 [1,3,0,9,12,7,10,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a42101c318818c2),(3334,p 0x264210),(3333,p 0x4210)] ?_
  decide +kernel

theorem step416614 : Forces 13 101 15 [1,3,0,9,0,7,10,12,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416615 : Forces 13 101 15 [1,3,14,9,0,7,10,12,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step437506 : Forces 13 101 16 [1,3,0,9,14,7,10,12,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446198 : Forces 13 101 17 [1,3,15,9,14,7,10,12,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step446199 : Forces 13 101 17 [1,3,15,9,14,7,10,12,16,5,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step437507 : Forces 13 101 16 [1,3,15,9,14,7,10,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step446198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437508 : Forces 13 101 16 [1,3,0,9,14,7,10,12,15,5,6,2] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step416616 : Forces 13 101 15 [1,3,0,9,14,7,10,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step437506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437509 : Forces 13 101 16 [1,3,0,9,0,7,10,12,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step437510 : Forces 13 101 16 [1,3,15,9,0,7,10,12,14,5,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437511 : Forces 13 101 16 [1,3,0,9,15,7,10,12,14,5,6,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step416617 : Forces 13 101 15 [1,3,0,9,0,7,10,12,14,5,6,2] [] Required := by
  refine splitGap ?_ step437509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437510⟩, True.intro⟩, step437511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374117 : Forces 13 101 14 [1,3,0,9,0,7,10,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step416614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416615⟩, True.intro⟩, step416616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296964 : Forces 13 101 13 [1,3,0,9,0,7,10,12,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374117
  decide +kernel

theorem step296965 : Forces 13 101 13 [1,3,0,9,0,7,10,0,12,5,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step206010 : Forces 13 101 12 [1,3,0,9,0,7,10,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296962⟩, True.intro⟩, step296963⟩, True.intro⟩, True.intro⟩, step296964⟩, step296965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131293 : Forces 13 101 11 [1,3,0,9,0,7,10,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206010
  decide +kernel

theorem step296966 : Forces 13 101 13 [1,3,0,9,0,7,0,10,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step296967 : Forces 13 101 13 [1,3,12,9,0,7,0,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step416618 : Forces 13 101 15 [1,3,0,9,12,7,0,10,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437512 : Forces 13 101 16 [1,3,14,9,12,7,0,10,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step446200 : Forces 13 101 17 [1,3,14,9,12,7,15,10,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step446201 : Forces 13 101 17 [1,3,14,9,12,7,15,10,16,5,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step437513 : Forces 13 101 16 [1,3,14,9,12,7,15,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step446200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437514 : Forces 13 101 16 [1,3,14,9,12,7,0,10,15,5,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step416619 : Forces 13 101 15 [1,3,14,9,12,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step437512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437513⟩, True.intro⟩, step437514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416620 : Forces 13 101 15 [1,3,0,9,12,7,14,10,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step416621 : Forces 13 101 15 [1,3,0,9,12,7,0,10,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step374118 : Forces 13 101 14 [1,3,0,9,12,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step416618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416620⟩, True.intro⟩, step416621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296968 : Forces 13 101 13 [1,3,0,9,12,7,0,10,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374118
  decide +kernel

theorem step416622 : Forces 13 101 15 [1,3,0,9,0,7,12,10,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step437515 : Forces 13 101 16 [1,3,14,9,0,7,12,10,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step437516 : Forces 13 101 16 [1,3,14,9,15,7,12,10,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step437517 : Forces 13 101 16 [1,3,14,9,0,7,12,10,15,5,6,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step416623 : Forces 13 101 15 [1,3,14,9,0,7,12,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step437515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437518 : Forces 13 101 16 [1,3,0,9,14,7,12,10,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437519 : Forces 13 101 16 [1,3,15,9,14,7,12,10,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step437520 : Forces 13 101 16 [1,3,0,9,14,7,12,10,15,5,6,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step416624 : Forces 13 101 15 [1,3,0,9,14,7,12,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step437518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416625 : Forces 13 101 15 [1,3,0,9,0,7,12,10,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step374119 : Forces 13 101 14 [1,3,0,9,0,7,12,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step416622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416623⟩, True.intro⟩, step416624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296969 : Forces 13 101 13 [1,3,0,9,0,7,12,10,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374119
  decide +kernel

theorem step296970 : Forces 13 101 13 [1,3,0,9,0,7,0,10,12,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step206011 : Forces 13 101 12 [1,3,0,9,0,7,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step296966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296967⟩, True.intro⟩, step296968⟩, True.intro⟩, step296969⟩, True.intro⟩, step296970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131294 : Forces 13 101 11 [1,3,0,9,0,7,0,10,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206011
  decide +kernel

theorem step131295 : Forces 13 101 11 [1,3,0,9,0,7,0,0,10,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step72441 : Forces 13 101 10 [1,3,0,9,0,7,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step131290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131291⟩, True.intro⟩, step131292⟩, True.intro⟩, step131293⟩, step131294⟩, step131295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72442 : Forces 13 101 10 [1,3,0,0,9,7,0,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step72443 : Forces 13 101 10 [1,3,0,0,0,7,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step131296 : Forces 13 101 11 [1,3,0,0,0,7,0,9,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131297 : Forces 13 101 11 [1,3,10,0,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step296971 : Forces 13 101 13 [1,3,0,10,0,7,0,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step296972 : Forces 13 101 13 [1,3,12,10,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step416626 : Forces 13 101 15 [1,3,0,10,12,7,0,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437521 : Forces 13 101 16 [1,3,14,10,12,7,0,9,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437522 : Forces 13 101 16 [1,3,14,10,12,7,15,9,0,5,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step437523 : Forces 13 101 16 [1,3,14,10,12,7,0,9,15,5,6,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step416627 : Forces 13 101 15 [1,3,14,10,12,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step437521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437522⟩, True.intro⟩, step437523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437524 : Forces 13 101 16 [1,3,0,10,12,7,14,9,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437525 : Forces 13 101 16 [1,3,15,10,12,7,14,9,0,5,6,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step437526 : Forces 13 101 16 [1,3,0,10,12,7,14,9,15,5,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step416628 : Forces 13 101 15 [1,3,0,10,12,7,14,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step437524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416629 : Forces 13 101 15 [1,3,0,10,12,7,0,9,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step374120 : Forces 13 101 14 [1,3,0,10,12,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416628⟩, True.intro⟩, step416629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296973 : Forces 13 101 13 [1,3,0,10,12,7,0,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374120
  decide +kernel

theorem step416630 : Forces 13 101 15 [1,3,0,10,0,7,12,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416631 : Forces 13 101 15 [1,3,14,10,0,7,12,9,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step416632 : Forces 13 101 15 [1,3,0,10,14,7,12,9,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step416633 : Forces 13 101 15 [1,3,0,10,0,7,12,9,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step374121 : Forces 13 101 14 [1,3,0,10,0,7,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416631⟩, True.intro⟩, step416632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296974 : Forces 13 101 13 [1,3,0,10,0,7,12,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374121
  decide +kernel

theorem step296975 : Forces 13 101 13 [1,3,0,10,0,7,0,9,12,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step206012 : Forces 13 101 12 [1,3,0,10,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296972⟩, True.intro⟩, step296973⟩, True.intro⟩, step296974⟩, True.intro⟩, step296975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131298 : Forces 13 101 11 [1,3,0,10,0,7,0,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206012
  decide +kernel

theorem step296976 : Forces 13 101 13 [1,3,0,0,10,7,0,9,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step296977 : Forces 13 101 13 [1,3,12,0,10,7,0,9,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2108)] ?_
  decide +kernel

theorem step416634 : Forces 13 101 15 [1,3,0,12,10,7,0,9,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step416635 : Forces 13 101 15 [1,3,14,12,10,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step437527 : Forces 13 101 16 [1,3,0,12,10,7,14,9,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437528 : Forces 13 101 16 [1,3,15,12,10,7,14,9,0,5,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step437529 : Forces 13 101 16 [1,3,0,12,10,7,14,9,15,5,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step416636 : Forces 13 101 15 [1,3,0,12,10,7,14,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step437527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437530 : Forces 13 101 16 [1,3,0,12,10,7,0,9,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step437531 : Forces 13 101 16 [1,3,15,12,10,7,0,9,14,5,6,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step437532 : Forces 13 101 16 [1,3,0,12,10,7,15,9,14,5,6,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step416637 : Forces 13 101 15 [1,3,0,12,10,7,0,9,14,5,6,2] [] Required := by
  refine splitGap ?_ step437530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374122 : Forces 13 101 14 [1,3,0,12,10,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step416634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416636⟩, True.intro⟩, step416637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296978 : Forces 13 101 13 [1,3,0,12,10,7,0,9,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374122
  decide +kernel

theorem step296979 : Forces 13 101 13 [1,3,0,0,10,7,12,9,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x1494891c318818c2),(3334,p 0x94a42108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step296980 : Forces 13 101 13 [1,3,0,0,10,7,0,9,12,5,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step206013 : Forces 13 101 12 [1,3,0,0,10,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step296976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296977⟩, step296978⟩, True.intro⟩, True.intro⟩, step296979⟩, True.intro⟩, step296980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131299 : Forces 13 101 11 [1,3,0,0,10,7,0,9,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206013
  decide +kernel

theorem step131300 : Forces 13 101 11 [1,3,0,0,0,7,10,9,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x52523491c318818c2),(3334,p 0x2529162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step131301 : Forces 13 101 11 [1,3,0,0,0,7,0,9,10,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72444 : Forces 13 101 10 [1,3,0,0,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step131296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131297⟩, step131298⟩, step131299⟩, True.intro⟩, step131300⟩, True.intro⟩, step131301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72445 : Forces 13 101 10 [1,3,0,0,0,7,0,0,9,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33629 : Forces 13 101 9 [1,3,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step72439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72440⟩, step72441⟩, step72442⟩, True.intro⟩, step72443⟩, step72444⟩, step72445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14759 : Forces 13 101 8 [1,3,0,0,0,7,0,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step33629
  decide +kernel

end Pure13L101
