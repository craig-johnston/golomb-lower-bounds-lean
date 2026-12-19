import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26157 : Forces 13 101 9 [1,0,6,0,2,0,5,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step109659 : Forces 13 101 11 [1,8,6,0,2,0,5,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109660 : Forces 13 101 11 [1,8,6,10,2,0,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step109661 : Forces 13 101 11 [1,8,6,0,2,10,5,0,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step109662 : Forces 13 101 11 [1,8,6,0,2,0,5,10,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step176493 : Forces 13 101 12 [1,8,6,0,2,0,5,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176494 : Forces 13 101 12 [1,8,6,11,2,0,5,0,10,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step264428 : Forces 13 101 13 [1,8,6,0,2,11,5,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264429 : Forces 13 101 13 [1,8,6,12,2,11,5,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step264430 : Forces 13 101 13 [1,8,6,0,2,11,5,12,10,0,4,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step264431 : Forces 13 101 13 [1,8,6,0,2,11,5,0,10,12,4,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step176495 : Forces 13 101 12 [1,8,6,0,2,11,5,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step264428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264430⟩, True.intro⟩, step264431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264432 : Forces 13 101 13 [1,8,6,0,2,0,5,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264433 : Forces 13 101 13 [1,8,6,12,2,0,5,11,10,0,4,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step264434 : Forces 13 101 13 [1,8,6,0,2,12,5,11,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264435 : Forces 13 101 13 [1,8,6,0,2,0,5,11,10,12,4,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step176496 : Forces 13 101 12 [1,8,6,0,2,0,5,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step264432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264433⟩, True.intro⟩, step264434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176497 : Forces 13 101 12 [1,8,6,0,2,0,5,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109663 : Forces 13 101 11 [1,8,6,0,2,0,5,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step176493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176494⟩, True.intro⟩, step176495⟩, True.intro⟩, step176496⟩, True.intro⟩, step176497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109664 : Forces 13 101 11 [1,8,6,0,2,0,5,0,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step57441 : Forces 13 101 10 [1,8,6,0,2,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step109659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109660⟩, True.intro⟩, step109661⟩, True.intro⟩, step109662⟩, step109663⟩, step109664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26158 : Forces 13 101 9 [1,8,6,0,2,0,5,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57441
  decide +kernel

theorem step26159 : Forces 13 101 9 [1,0,6,8,2,0,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step26160 : Forces 13 101 9 [1,0,6,0,2,8,5,0,0,0,4,3] [] Required := by
  refine priced 10003 [(435,p 0x32caa4a0e250612828f1c83162882),(761,p 0x32ca64a0e210610828d14830e1882),(326,p 0xcaa990838b10830e1882),(543,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step57442 : Forces 13 101 10 [1,0,6,0,2,0,5,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step176498 : Forces 13 101 12 [1,9,6,0,2,0,5,8,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176499 : Forces 13 101 12 [1,9,6,11,2,0,5,8,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step176500 : Forces 13 101 12 [1,9,6,0,2,11,5,8,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step176501 : Forces 13 101 12 [1,9,6,0,2,0,5,8,11,0,4,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step176502 : Forces 13 101 12 [1,9,6,0,2,0,5,8,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109665 : Forces 13 101 11 [1,9,6,0,2,0,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step176498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176499⟩, True.intro⟩, step176500⟩, True.intro⟩, True.intro⟩, step176501⟩, step176502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57443 : Forces 13 101 10 [1,9,6,0,2,0,5,8,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109665
  decide +kernel

theorem step57444 : Forces 13 101 10 [1,0,6,9,2,0,5,8,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0xcb26250252726418a1cc4162882),(834,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step57445 : Forces 13 101 10 [1,0,6,0,2,9,5,8,0,0,4,3] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261692932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step57446 : Forces 13 101 10 [1,0,6,0,2,0,5,8,9,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step57447 : Forces 13 101 10 [1,0,6,0,2,0,5,8,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step26161 : Forces 13 101 9 [1,0,6,0,2,0,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step57442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57443⟩, True.intro⟩, step57444⟩, True.intro⟩, step57445⟩, True.intro⟩, True.intro⟩, step57446⟩, step57447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57448 : Forces 13 101 10 [1,0,6,0,2,0,5,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step176503 : Forces 13 101 12 [1,9,6,0,2,0,5,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176504 : Forces 13 101 12 [1,9,6,11,2,0,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step176505 : Forces 13 101 12 [1,9,6,0,2,11,5,0,8,0,4,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step176506 : Forces 13 101 12 [1,9,6,0,2,0,5,11,8,0,4,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step176507 : Forces 13 101 12 [1,9,6,0,2,0,5,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109666 : Forces 13 101 11 [1,9,6,0,2,0,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step176503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176504⟩, True.intro⟩, step176505⟩, True.intro⟩, step176506⟩, True.intro⟩, step176507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57449 : Forces 13 101 10 [1,9,6,0,2,0,5,0,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109666
  decide +kernel

theorem step57450 : Forces 13 101 10 [1,0,6,9,2,0,5,0,8,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step57451 : Forces 13 101 10 [1,0,6,0,2,9,5,0,8,0,4,3] [] Required := by
  refine priced 10001 [(385,p 0x1931492e520e250612828f1c83162882),(769,p 0x193149264a0e210610828d14830e1882),(384,p 0x64b524990838b14830e1882),(1154,p 0xa1082)] ?_
  decide +kernel

theorem step57452 : Forces 13 101 10 [1,0,6,0,2,0,5,9,8,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step57453 : Forces 13 101 10 [1,0,6,0,2,0,5,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26162 : Forces 13 101 9 [1,0,6,0,2,0,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step57448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57449⟩, True.intro⟩, step57450⟩, True.intro⟩, step57451⟩, True.intro⟩, step57452⟩, True.intro⟩, step57453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57454 : Forces 13 101 10 [1,0,6,0,2,0,5,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step57455 : Forces 13 101 10 [1,9,6,0,2,0,5,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step57456 : Forces 13 101 10 [1,0,6,9,2,0,5,0,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step57457 : Forces 13 101 10 [1,0,6,0,2,9,5,0,0,8,4,3] [] Required := by
  refine priced 5001 [(139,p 0xcb2620e2d061482911c831e3882),(324,p 0x32990838d14830e1882),(509,p 0x9a6420e14840e1882)] ?_
  decide +kernel

theorem step109667 : Forces 13 101 11 [1,0,6,0,2,0,5,9,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step354456 : Forces 13 101 14 [1,10,6,0,2,0,5,9,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step354457 : Forces 13 101 14 [1,10,6,13,2,0,5,9,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step354458 : Forces 13 101 14 [1,10,6,0,2,13,5,9,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step354459 : Forces 13 101 14 [1,10,6,0,2,0,5,9,13,8,4,3] [] Required := by
  refine priced 11 [(1,p 0x44831458a41852082902),(1,p 0xf18c5162106),(2,p 0x318c)] ?_
  decide +kernel

theorem step264436 : Forces 13 101 13 [1,10,6,0,2,0,5,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step354456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354457⟩, True.intro⟩, step354458⟩, True.intro⟩, True.intro⟩, step354459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176508 : Forces 13 101 12 [1,10,6,0,2,0,5,9,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step264436
  decide +kernel

theorem step109668 : Forces 13 101 11 [1,10,6,0,2,0,5,9,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step176508
  decide +kernel

theorem step109669 : Forces 13 101 11 [1,0,6,10,2,0,5,9,0,8,4,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109670 : Forces 13 101 11 [1,0,6,0,2,10,5,9,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step109671 : Forces 13 101 11 [1,0,6,0,2,0,5,9,10,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step57458 : Forces 13 101 10 [1,0,6,0,2,0,5,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step109667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109668⟩, True.intro⟩, step109669⟩, True.intro⟩, step109670⟩, True.intro⟩, True.intro⟩, step109671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57459 : Forces 13 101 10 [1,0,6,0,2,0,5,0,9,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26163 : Forces 13 101 9 [1,0,6,0,2,0,5,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step57454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57455⟩, True.intro⟩, step57456⟩, True.intro⟩, step57457⟩, True.intro⟩, step57458⟩, step57459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11913 : Forces 13 101 8 [1,0,6,0,2,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step26157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26158⟩, True.intro⟩, step26159⟩, True.intro⟩, step26160⟩, True.intro⟩, step26161⟩, step26162⟩, step26163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5076 : Forces 13 101 7 [1,0,6,0,2,0,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11913
  decide +kernel

theorem step5077 : Forces 13 101 7 [1,0,0,6,2,0,5,0,0,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x65964c41ca92628931079e3882),(476,p 0x6595ca41c89062873105962882),(238,p 0x65954a41c88e62873105962882),(715,p 0x294a0a1082)] ?_
  decide +kernel

theorem step5078 : Forces 13 101 7 [1,0,0,0,2,6,5,0,0,0,4,3] [] Required := by
  refine priced 10001 [(238,p 0x65964c41c620c2d052689e3882),(417,p 0x6594c941c420c21051e68e1882),(357,p 0x1955321071638e1882),(238,p 0x1955121071638e1882),(357,p 0x194d121071638e1882),(328,p 0x25291638a1082),(505,p 0x94a438a1082)] ?_
  decide +kernel

theorem step26164 : Forces 13 101 9 [1,0,0,0,2,0,5,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step109672 : Forces 13 101 11 [1,8,0,0,2,0,5,6,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step264437 : Forces 13 101 13 [1,8,10,0,2,0,5,6,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step264438 : Forces 13 101 13 [1,8,10,12,2,0,5,6,0,0,4,3] [] Required := by
  refine priced 5000 [(156,p 0x1964c4a05a4e4483143988),(469,p 0x1964a4a04a4e4483143988)] ?_
  decide +kernel

theorem step264439 : Forces 13 101 13 [1,8,10,0,2,12,5,6,0,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step264440 : Forces 13 101 13 [1,8,10,0,2,0,5,6,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step264441 : Forces 13 101 13 [1,8,10,0,2,0,5,6,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step176509 : Forces 13 101 12 [1,8,10,0,2,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step264437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264438⟩, True.intro⟩, step264439⟩, True.intro⟩, True.intro⟩, step264440⟩, step264441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109673 : Forces 13 101 11 [1,8,10,0,2,0,5,6,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step176509
  decide +kernel

theorem step109674 : Forces 13 101 11 [1,8,0,10,2,0,5,6,0,0,4,3] [] Required := by
  refine priced 9997 [(357,p 0x1964c4a0624e4c9314418834518828c2),(714,p 0x1964a4a04a4e44831439882c518828c2),(715,p 0x5294)] ?_
  decide +kernel

theorem step109675 : Forces 13 101 11 [1,8,0,0,2,10,5,6,0,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0524e252612929134518828c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step109676 : Forces 13 101 11 [1,8,0,0,2,0,5,6,10,0,4,3] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step264442 : Forces 13 101 13 [1,8,0,0,2,0,5,6,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step354460 : Forces 13 101 14 [1,8,12,0,2,0,5,6,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step444922 : Forces 13 101 17 [1,8,12,13,2,0,5,6,0,10,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step444923 : Forces 13 101 17 [1,8,12,13,2,16,5,6,0,10,4,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step444924 : Forces 13 101 17 [1,8,12,13,2,0,5,6,16,10,4,3] [] Required := by
  refine collision 1 4 8 12 33 ?_
  decide +kernel

theorem step433257 : Forces 13 101 16 [1,8,12,13,2,0,5,6,0,10,4,3] [] Required := by
  refine splitGap ?_ step444922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444923⟩, True.intro⟩, True.intro⟩, step444924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406621 : Forces 13 101 15 [1,8,12,13,2,0,5,6,0,10,4,3] [] Required := by
  refine advance 3 5 ?_ step433257
  decide +kernel

theorem step354461 : Forces 13 101 14 [1,8,12,13,2,0,5,6,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step406621
  decide +kernel

theorem step354462 : Forces 13 101 14 [1,8,12,0,2,13,5,6,0,10,4,3] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step354463 : Forces 13 101 14 [1,8,12,0,2,0,5,6,13,10,4,3] [] Required := by
  refine priced 9996 [(76,p 0x54a31499041882084102),(687,p 0x4c931478a41852082902),(153,p 0x4c831478a41852082902)] ?_
  decide +kernel

theorem step264443 : Forces 13 101 13 [1,8,12,0,2,0,5,6,0,10,4,3] [] Required := by
  refine splitGap ?_ step354460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354461⟩, True.intro⟩, step354462⟩, True.intro⟩, True.intro⟩, step354463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264444 : Forces 13 101 13 [1,8,0,12,2,0,5,6,0,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step264445 : Forces 13 101 13 [1,8,0,0,2,12,5,6,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step264446 : Forces 13 101 13 [1,8,0,0,2,0,5,6,12,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step176510 : Forces 13 101 12 [1,8,0,0,2,0,5,6,0,10,4,3] [] Required := by
  refine splitGap ?_ step264442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264443⟩, step264444⟩, True.intro⟩, step264445⟩, True.intro⟩, True.intro⟩, step264446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109677 : Forces 13 101 11 [1,8,0,0,2,0,5,6,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step176510
  decide +kernel

theorem step57460 : Forces 13 101 10 [1,8,0,0,2,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step109672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109673⟩, step109674⟩, True.intro⟩, step109675⟩, True.intro⟩, True.intro⟩, step109676⟩, step109677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26165 : Forces 13 101 9 [1,8,0,0,2,0,5,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57460
  decide +kernel

theorem step57461 : Forces 13 101 10 [1,0,8,0,2,0,5,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step264447 : Forces 13 101 13 [1,9,8,0,2,0,5,6,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step264448 : Forces 13 101 13 [1,9,8,12,2,0,5,6,0,0,4,3] [] Required := by
  refine priced 5000 [(156,p 0x1964c4a05a4e4483143988),(469,p 0x1964a4a04a4e4483143988)] ?_
  decide +kernel

theorem step264449 : Forces 13 101 13 [1,9,8,0,2,12,5,6,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step264450 : Forces 13 101 13 [1,9,8,0,2,0,5,6,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step354464 : Forces 13 101 14 [1,9,8,0,2,0,5,6,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step354465 : Forces 13 101 14 [1,9,8,13,2,0,5,6,0,12,4,3] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4483143188)] ?_
  decide +kernel

theorem step354466 : Forces 13 101 14 [1,9,8,0,2,13,5,6,0,12,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step354467 : Forces 13 101 14 [1,9,8,0,2,0,5,6,13,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step264451 : Forces 13 101 13 [1,9,8,0,2,0,5,6,0,12,4,3] [] Required := by
  refine splitGap ?_ step354464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354465⟩, True.intro⟩, step354466⟩, True.intro⟩, True.intro⟩, step354467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176511 : Forces 13 101 12 [1,9,8,0,2,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step264447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264448⟩, True.intro⟩, step264449⟩, True.intro⟩, True.intro⟩, step264450⟩, step264451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109678 : Forces 13 101 11 [1,9,8,0,2,0,5,6,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step176511
  decide +kernel

theorem step57462 : Forces 13 101 10 [1,9,8,0,2,0,5,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109678
  decide +kernel

theorem step57463 : Forces 13 101 10 [1,0,8,9,2,0,5,6,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57464 : Forces 13 101 10 [1,0,8,0,2,9,5,6,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57465 : Forces 13 101 10 [1,0,8,0,2,0,5,6,9,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step109679 : Forces 13 101 11 [1,0,8,0,2,0,5,6,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109680 : Forces 13 101 11 [1,10,8,0,2,0,5,6,0,9,4,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step109681 : Forces 13 101 11 [1,0,8,10,2,0,5,6,0,9,4,3] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e448314398818c3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step109682 : Forces 13 101 11 [1,0,8,0,2,10,5,6,0,9,4,3] [] Required := by
  refine priced 9998 [(263,p 0x64c4a0624e312618929120831a3082),(1053,p 0xa92940b14830e1882),(789,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step109683 : Forces 13 101 11 [1,0,8,0,2,0,5,6,10,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step57466 : Forces 13 101 10 [1,0,8,0,2,0,5,6,0,9,4,3] [] Required := by
  refine splitGap ?_ step109679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109680⟩, True.intro⟩, step109681⟩, True.intro⟩, step109682⟩, True.intro⟩, True.intro⟩, step109683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26166 : Forces 13 101 9 [1,0,8,0,2,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step57461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57462⟩, True.intro⟩, step57463⟩, True.intro⟩, step57464⟩, True.intro⟩, True.intro⟩, step57465⟩, step57466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26167 : Forces 13 101 9 [1,0,0,8,2,0,5,6,0,0,4,3] [] Required := by
  refine priced 50 [(3,p 0x32c98940c49c89062883106962882),(2,p 0x32c94940949c89062883106962882)] ?_
  decide +kernel

theorem step26168 : Forces 13 101 9 [1,0,0,0,2,8,5,6,0,0,4,3] [] Required := by
  refine priced 9999 [(86,p 0x32c98940c49c624c3125268a24082),(29,p 0x32c98940c49c624c2525268a24082),(86,p 0x32c98940c49c624c25251e79e3882),(891,p 0xcb24a5025271a4922082),(431,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step26169 : Forces 13 101 9 [1,0,0,0,2,0,5,6,8,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step26170 : Forces 13 101 9 [1,0,0,0,2,0,5,6,0,8,4,3] [] Required := by
  refine priced 9998 [(588,p 0x19312818939324c5226962882),(147,p 0x19312814939120c5226962882),(294,p 0x12948f1cc51648e1882),(147,p 0xd18c51638a1082),(1324,p 0x38a1082)] ?_
  decide +kernel

theorem step11914 : Forces 13 101 8 [1,0,0,0,2,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step26164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26165⟩, step26166⟩, step26167⟩, True.intro⟩, step26168⟩, True.intro⟩, True.intro⟩, step26169⟩, step26170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5079 : Forces 13 101 7 [1,0,0,0,2,0,5,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11914
  decide +kernel

theorem step26171 : Forces 13 101 9 [1,0,0,0,2,0,5,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step109684 : Forces 13 101 11 [1,8,0,0,2,0,5,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176512 : Forces 13 101 12 [1,8,10,0,2,0,5,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176513 : Forces 13 101 12 [1,8,10,11,2,0,5,0,6,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step176514 : Forces 13 101 12 [1,8,10,0,2,11,5,0,6,0,4,3] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step176515 : Forces 13 101 12 [1,8,10,0,2,0,5,11,6,0,4,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step176516 : Forces 13 101 12 [1,8,10,0,2,0,5,0,6,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step109685 : Forces 13 101 11 [1,8,10,0,2,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step176512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176513⟩, True.intro⟩, step176514⟩, True.intro⟩, step176515⟩, True.intro⟩, step176516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176517 : Forces 13 101 12 [1,8,0,10,2,0,5,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step176518 : Forces 13 101 12 [1,8,11,10,2,0,5,0,6,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step176519 : Forces 13 101 12 [1,8,0,10,2,11,5,0,6,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524c9883894184a0a34618830c2),(123,p 0x64c524c9283894184a0a34618830c2),(247,p 0x64c524c9283894184a0a34518828c2),(618,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step176520 : Forces 13 101 12 [1,8,0,10,2,0,5,11,6,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(263,p 0xc98a48c520528e44831439882c518828c2),(264,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step176521 : Forces 13 101 12 [1,8,0,10,2,0,5,0,6,11,4,3] [] Required := by
  refine priced 5 [(1,p 0x2a4a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step109686 : Forces 13 101 11 [1,8,0,10,2,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step176517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176518⟩, True.intro⟩, True.intro⟩, step176519⟩, True.intro⟩, step176520⟩, True.intro⟩, step176521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176522 : Forces 13 101 12 [1,8,0,0,2,10,5,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354468 : Forces 13 101 14 [1,8,11,0,2,10,5,0,6,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354469 : Forces 13 101 14 [1,8,11,13,2,10,5,0,6,0,4,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step354470 : Forces 13 101 14 [1,8,11,0,2,10,5,13,6,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step354471 : Forces 13 101 14 [1,8,11,0,2,10,5,0,6,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step264452 : Forces 13 101 13 [1,8,11,0,2,10,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step354468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354470⟩, True.intro⟩, step354471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176523 : Forces 13 101 12 [1,8,11,0,2,10,5,0,6,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264452
  decide +kernel

theorem step176524 : Forces 13 101 12 [1,8,0,11,2,10,5,0,6,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524c9883894184a0a34618830c2),(123,p 0x64c524c9283894184a0a34618830c2),(247,p 0x64c524c9283894184a0a34518828c2),(618,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step176525 : Forces 13 101 12 [1,8,0,0,2,10,5,11,6,0,4,3] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step176526 : Forces 13 101 12 [1,8,0,0,2,10,5,0,6,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step109687 : Forces 13 101 11 [1,8,0,0,2,10,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step176522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176523⟩, step176524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176525⟩, True.intro⟩, step176526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109688 : Forces 13 101 11 [1,8,0,0,2,0,5,10,6,0,4,3] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step109689 : Forces 13 101 11 [1,8,0,0,2,0,5,0,6,10,4,3] [] Required := by
  refine priced 40 [(2,p 0x64a41c992628f34518828c2),(1,p 0x4c941c78e628f2c318818c2),(3,p 0x4c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step57467 : Forces 13 101 10 [1,8,0,0,2,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step109684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109685⟩, step109686⟩, True.intro⟩, step109687⟩, True.intro⟩, step109688⟩, True.intro⟩, step109689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26172 : Forces 13 101 9 [1,8,0,0,2,0,5,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57467
  decide +kernel

theorem step57468 : Forces 13 101 10 [1,0,8,0,2,0,5,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step176527 : Forces 13 101 12 [1,9,8,0,2,0,5,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176528 : Forces 13 101 12 [1,9,8,11,2,0,5,0,6,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step176529 : Forces 13 101 12 [1,9,8,0,2,11,5,0,6,0,4,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step176530 : Forces 13 101 12 [1,9,8,0,2,0,5,11,6,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step176531 : Forces 13 101 12 [1,9,8,0,2,0,5,0,6,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step109690 : Forces 13 101 11 [1,9,8,0,2,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step176527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176528⟩, True.intro⟩, step176529⟩, True.intro⟩, step176530⟩, True.intro⟩, step176531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57469 : Forces 13 101 10 [1,9,8,0,2,0,5,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109690
  decide +kernel

theorem step57470 : Forces 13 101 10 [1,0,8,9,2,0,5,0,6,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step57471 : Forces 13 101 10 [1,0,8,0,2,9,5,0,6,0,4,3] [] Required := by
  refine priced 10001 [(385,p 0x1931492e520e250612828f1c83162882),(769,p 0x193149264a0e210610828d14830e1882),(384,p 0x64b524990838b14830e1882),(1154,p 0xa1082)] ?_
  decide +kernel

theorem step57472 : Forces 13 101 10 [1,0,8,0,2,0,5,9,6,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step57473 : Forces 13 101 10 [1,0,8,0,2,0,5,0,6,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26173 : Forces 13 101 9 [1,0,8,0,2,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step57468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57469⟩, True.intro⟩, step57470⟩, True.intro⟩, step57471⟩, True.intro⟩, step57472⟩, True.intro⟩, step57473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26174 : Forces 13 101 9 [1,0,0,8,2,0,5,0,6,0,4,3] [] Required := by
  refine priced 10000 [(427,p 0x32629264c41c99262883107962882),(47,p 0x32629264b41c99062873106962882),(379,p 0x32629254941c78e62873105962882),(284,p 0x3262924c941c78e628731058e1882),(1019,p 0xa1082)] ?_
  decide +kernel

theorem step26175 : Forces 13 101 9 [1,0,0,0,2,8,5,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c21051e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step26176 : Forces 13 101 9 [1,0,0,0,2,0,5,8,6,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step26177 : Forces 13 101 9 [1,0,0,0,2,0,5,0,6,8,4,3] [] Required := by
  refine priced 5 [(1,p 0xa92838f1cc51a58e1882)] ?_
  decide +kernel

theorem step11915 : Forces 13 101 8 [1,0,0,0,2,0,5,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step26171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26172⟩, step26173⟩, step26174⟩, True.intro⟩, step26175⟩, True.intro⟩, step26176⟩, True.intro⟩, step26177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5080 : Forces 13 101 7 [1,0,0,0,2,0,5,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11915
  decide +kernel

end Pure13L101
