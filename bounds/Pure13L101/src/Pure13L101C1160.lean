import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36004 : Forces 13 101 9 [1,0,6,0,3,0,4,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step136487 : Forces 13 101 11 [1,8,6,0,3,0,4,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step136488 : Forces 13 101 11 [1,8,6,10,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step136489 : Forces 13 101 11 [1,8,6,0,3,10,4,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136490 : Forces 13 101 11 [1,8,6,0,3,0,4,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step213251 : Forces 13 101 12 [1,8,6,0,3,0,4,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213252 : Forces 13 101 12 [1,8,6,11,3,0,4,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213253 : Forces 13 101 12 [1,8,6,0,3,11,4,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step213254 : Forces 13 101 12 [1,8,6,0,3,0,4,11,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step213255 : Forces 13 101 12 [1,8,6,0,3,0,4,0,10,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step136491 : Forces 13 101 11 [1,8,6,0,3,0,4,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step213251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213252⟩, True.intro⟩, step213253⟩, True.intro⟩, step213254⟩, True.intro⟩, step213255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136492 : Forces 13 101 11 [1,8,6,0,3,0,4,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76367 : Forces 13 101 10 [1,8,6,0,3,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step136487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136488⟩, True.intro⟩, step136489⟩, True.intro⟩, step136490⟩, step136491⟩, step136492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36005 : Forces 13 101 9 [1,8,6,0,3,0,4,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76367
  decide +kernel

theorem step36006 : Forces 13 101 9 [1,0,6,8,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 100 [(3,p 0x32cb2620e4c8314418820c31a3082),(1,p 0x32cb2620e44831439881cc3162882),(4,p 0x19655250722398a18c4162882),(2,p 0x19653250722398a18c4122082),(3,p 0xcaa990838f18c5122082)] ?_
  decide +kernel

theorem step36007 : Forces 13 101 9 [1,0,6,0,3,8,4,0,0,0,5,2] [] Required := by
  refine priced 10001 [(317,p 0x32caa4a0e250612828f1c83162882),(993,p 0x32ca64a0e210610828d14830e1882),(39,p 0xcaa890838b10830e1882),(556,p 0x329a2420e14840e1882),(555,p 0x25290a1082)] ?_
  decide +kernel

theorem step76368 : Forces 13 101 10 [1,0,6,0,3,0,4,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step213256 : Forces 13 101 12 [1,9,6,0,3,0,4,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213257 : Forces 13 101 12 [1,9,6,11,3,0,4,8,0,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step213258 : Forces 13 101 12 [1,9,6,0,3,11,4,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step378771 : Forces 13 101 14 [1,9,6,0,3,0,4,8,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step378772 : Forces 13 101 14 [1,9,6,13,3,0,4,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step378773 : Forces 13 101 14 [1,9,6,0,3,13,4,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step378774 : Forces 13 101 14 [1,9,6,0,3,0,4,8,11,13,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step305959 : Forces 13 101 13 [1,9,6,0,3,0,4,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step378771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378772⟩, True.intro⟩, step378773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213259 : Forces 13 101 12 [1,9,6,0,3,0,4,8,11,0,5,2] [] Required := by
  refine advance 6 8 ?_ step305959
  decide +kernel

theorem step213260 : Forces 13 101 12 [1,9,6,0,3,0,4,8,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step136493 : Forces 13 101 11 [1,9,6,0,3,0,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step213256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213257⟩, True.intro⟩, step213258⟩, True.intro⟩, True.intro⟩, step213259⟩, step213260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76369 : Forces 13 101 10 [1,9,6,0,3,0,4,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136493
  decide +kernel

theorem step76370 : Forces 13 101 10 [1,0,6,9,3,0,4,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step76371 : Forces 13 101 10 [1,0,6,0,3,9,4,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step76372 : Forces 13 101 10 [1,0,6,0,3,0,4,8,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step136494 : Forces 13 101 11 [1,0,6,0,3,0,4,8,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136495 : Forces 13 101 11 [1,10,6,0,3,0,4,8,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step136496 : Forces 13 101 11 [1,0,6,10,3,0,4,8,0,9,5,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step136497 : Forces 13 101 11 [1,0,6,0,3,10,4,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step136498 : Forces 13 101 11 [1,0,6,0,3,0,4,8,10,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step76373 : Forces 13 101 10 [1,0,6,0,3,0,4,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step136494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136495⟩, True.intro⟩, step136496⟩, True.intro⟩, step136497⟩, True.intro⟩, True.intro⟩, step136498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36008 : Forces 13 101 9 [1,0,6,0,3,0,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step76368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76369⟩, True.intro⟩, step76370⟩, True.intro⟩, step76371⟩, True.intro⟩, True.intro⟩, step76372⟩, step76373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76374 : Forces 13 101 10 [1,0,6,0,3,0,4,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213261 : Forces 13 101 12 [1,9,6,0,3,0,4,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213262 : Forces 13 101 12 [1,9,6,11,3,0,4,0,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step213263 : Forces 13 101 12 [1,9,6,0,3,11,4,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step213264 : Forces 13 101 12 [1,9,6,0,3,0,4,11,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step213265 : Forces 13 101 12 [1,9,6,0,3,0,4,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step136499 : Forces 13 101 11 [1,9,6,0,3,0,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step213261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213262⟩, True.intro⟩, step213263⟩, True.intro⟩, step213264⟩, True.intro⟩, step213265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76375 : Forces 13 101 10 [1,9,6,0,3,0,4,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136499
  decide +kernel

theorem step76376 : Forces 13 101 10 [1,0,6,9,3,0,4,0,8,0,5,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step136500 : Forces 13 101 11 [1,0,6,0,3,9,4,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136501 : Forces 13 101 11 [1,10,6,0,3,9,4,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step136502 : Forces 13 101 11 [1,0,6,10,3,9,4,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step136503 : Forces 13 101 11 [1,0,6,0,3,9,4,10,8,0,5,2] [] Required := by
  refine priced 10000 [(441,p 0x326292314814a38f1c831a3082),(147,p 0x19314914a40d18830e1882),(368,p 0xc98a48d18830e1882),(147,p 0xc98a48d14830e1882),(1471,p 0x294a0a1082)] ?_
  decide +kernel

theorem step136504 : Forces 13 101 11 [1,0,6,0,3,9,4,0,8,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x15210710830d14830e1882),(1,p 0x13210710830d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step76377 : Forces 13 101 10 [1,0,6,0,3,9,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step136500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136501⟩, True.intro⟩, step136502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136503⟩, True.intro⟩, step136504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76378 : Forces 13 101 10 [1,0,6,0,3,0,4,9,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76379 : Forces 13 101 10 [1,0,6,0,3,0,4,0,8,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36009 : Forces 13 101 9 [1,0,6,0,3,0,4,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step76374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76375⟩, True.intro⟩, step76376⟩, True.intro⟩, step76377⟩, True.intro⟩, step76378⟩, True.intro⟩, step76379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76380 : Forces 13 101 10 [1,0,6,0,3,0,4,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76381 : Forces 13 101 10 [1,9,6,0,3,0,4,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step76382 : Forces 13 101 10 [1,0,6,9,3,0,4,0,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step76383 : Forces 13 101 10 [1,0,6,0,3,9,4,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step76384 : Forces 13 101 10 [1,0,6,0,3,0,4,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step76385 : Forces 13 101 10 [1,0,6,0,3,0,4,0,9,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36010 : Forces 13 101 9 [1,0,6,0,3,0,4,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step76380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76381⟩, True.intro⟩, step76382⟩, True.intro⟩, step76383⟩, True.intro⟩, step76384⟩, step76385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16114 : Forces 13 101 8 [1,0,6,0,3,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36005⟩, True.intro⟩, step36006⟩, True.intro⟩, step36007⟩, True.intro⟩, step36008⟩, step36009⟩, step36010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7402 : Forces 13 101 7 [1,0,6,0,3,0,4,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16114
  decide +kernel

theorem step7403 : Forces 13 101 7 [1,0,0,6,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 10000 [(245,p 0x65964c41c99262883107962882),(123,p 0x65964c41c99062883107962882),(644,p 0x65954941c89062873105962882),(31,p 0x6594c841c78e628731058e1882),(307,p 0x1525290a1082),(583,p 0x294a0a1082)] ?_
  decide +kernel

theorem step7404 : Forces 13 101 7 [1,0,0,0,3,6,4,0,0,0,5,2] [] Required := by
  refine priced 10004 [(263,p 0x65964c41c620c31052689e3882),(211,p 0x6595ca41c4a0c25052279e3882),(473,p 0x194d321071638e1882),(237,p 0x1725291638a1082),(737,p 0x5c94a438a1082),(237,p 0x94a438a1082)] ?_
  decide +kernel

theorem step36011 : Forces 13 101 9 [1,0,0,0,3,0,4,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step213266 : Forces 13 101 12 [1,8,0,0,3,0,4,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step305960 : Forces 13 101 13 [1,8,11,0,3,0,4,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step378775 : Forces 13 101 14 [1,8,11,12,3,0,4,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step378776 : Forces 13 101 14 [1,8,11,12,3,13,4,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step378777 : Forces 13 101 14 [1,8,11,12,3,0,4,6,13,0,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step378778 : Forces 13 101 14 [1,8,11,12,3,0,4,6,0,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step305961 : Forces 13 101 13 [1,8,11,12,3,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step378775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378776⟩, True.intro⟩, True.intro⟩, step378777⟩, step378778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305962 : Forces 13 101 13 [1,8,11,0,3,12,4,6,0,0,5,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step305963 : Forces 13 101 13 [1,8,11,0,3,0,4,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931488e41852082902),(277,p 0xc98a48c520628e4c931468c41852082902)] ?_
  decide +kernel

theorem step305964 : Forces 13 101 13 [1,8,11,0,3,0,4,6,0,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step213267 : Forces 13 101 12 [1,8,11,0,3,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step305960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305961⟩, True.intro⟩, step305962⟩, True.intro⟩, True.intro⟩, step305963⟩, step305964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305965 : Forces 13 101 13 [1,8,0,11,3,0,4,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378779 : Forces 13 101 14 [1,8,12,11,3,0,4,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step378780 : Forces 13 101 14 [1,8,12,11,3,13,4,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step378781 : Forces 13 101 14 [1,8,12,11,3,0,4,6,13,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step378782 : Forces 13 101 14 [1,8,12,11,3,0,4,6,0,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step305966 : Forces 13 101 13 [1,8,12,11,3,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step378779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378780⟩, True.intro⟩, True.intro⟩, step378781⟩, step378782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305967 : Forces 13 101 13 [1,8,0,11,3,12,4,6,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x32c98940a49c4a4c34518828c2),(172,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step305968 : Forces 13 101 13 [1,8,0,11,3,0,4,6,12,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c9314418834518828c2),(454,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step378783 : Forces 13 101 14 [1,8,0,11,3,0,4,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step438958 : Forces 13 101 16 [1,8,13,11,3,0,4,6,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step438959 : Forces 13 101 16 [1,8,13,11,3,15,4,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step438960 : Forces 13 101 16 [1,8,13,11,3,0,4,6,15,12,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step419320 : Forces 13 101 15 [1,8,13,11,3,0,4,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step438958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438959⟩, True.intro⟩, True.intro⟩, step438960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378784 : Forces 13 101 14 [1,8,13,11,3,0,4,6,0,12,5,2] [] Required := by
  refine advance 3 5 ?_ step419320
  decide +kernel

theorem step378785 : Forces 13 101 14 [1,8,0,11,3,13,4,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step378786 : Forces 13 101 14 [1,8,0,11,3,0,4,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step305969 : Forces 13 101 13 [1,8,0,11,3,0,4,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step378783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378784⟩, True.intro⟩, True.intro⟩, step378785⟩, True.intro⟩, True.intro⟩, step378786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213268 : Forces 13 101 12 [1,8,0,11,3,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step305965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305966⟩, True.intro⟩, True.intro⟩, step305967⟩, True.intro⟩, True.intro⟩, step305968⟩, step305969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213269 : Forces 13 101 12 [1,8,0,0,3,11,4,6,0,0,5,2] [] Required := by
  refine priced 10006 [(127,p 0x1964c4a0624e31261892954c818840c2),(126,p 0x1964c4a0624e312616929344718838c2),(127,p 0x1964c4a0624e292612929344618830c2),(1266,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step213270 : Forces 13 101 12 [1,8,0,0,3,0,4,6,11,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x19314918a40c51c992629134518828c2),(445,p 0x19314918a40c51c99262912c518828c2),(222,p 0x19314916a40a51c99262912c518828c2)] ?_
  decide +kernel

theorem step305970 : Forces 13 101 13 [1,8,0,0,3,0,4,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step378787 : Forces 13 101 14 [1,8,12,0,3,0,4,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378788 : Forces 13 101 14 [1,8,12,13,3,0,4,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step378789 : Forces 13 101 14 [1,8,12,0,3,13,4,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step378790 : Forces 13 101 14 [1,8,12,0,3,0,4,6,13,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step305971 : Forces 13 101 13 [1,8,12,0,3,0,4,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step378787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378788⟩, True.intro⟩, step378789⟩, True.intro⟩, True.intro⟩, step378790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378791 : Forces 13 101 14 [1,8,0,12,3,0,4,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419321 : Forces 13 101 15 [1,8,13,12,3,0,4,6,0,11,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step419322 : Forces 13 101 15 [1,8,13,12,3,14,4,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step419323 : Forces 13 101 15 [1,8,13,12,3,0,4,6,14,11,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step378792 : Forces 13 101 14 [1,8,13,12,3,0,4,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step419321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419322⟩, True.intro⟩, True.intro⟩, step419323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378793 : Forces 13 101 14 [1,8,0,12,3,13,4,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step378794 : Forces 13 101 14 [1,8,0,12,3,0,4,6,13,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step305972 : Forces 13 101 13 [1,8,0,12,3,0,4,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step378791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378792⟩, True.intro⟩, True.intro⟩, step378793⟩, True.intro⟩, True.intro⟩, step378794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305973 : Forces 13 101 13 [1,8,0,0,3,12,4,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step305974 : Forces 13 101 13 [1,8,0,0,3,0,4,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step213271 : Forces 13 101 12 [1,8,0,0,3,0,4,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step305970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305971⟩, step305972⟩, True.intro⟩, step305973⟩, True.intro⟩, True.intro⟩, step305974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136505 : Forces 13 101 11 [1,8,0,0,3,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step213266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213267⟩, step213268⟩, True.intro⟩, step213269⟩, True.intro⟩, True.intro⟩, step213270⟩, step213271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76386 : Forces 13 101 10 [1,8,0,0,3,0,4,6,0,0,5,2] [] Required := by
  refine advance 6 8 ?_ step136505
  decide +kernel

theorem step36012 : Forces 13 101 9 [1,8,0,0,3,0,4,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76386
  decide +kernel

theorem step76387 : Forces 13 101 10 [1,0,8,0,3,0,4,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step76388 : Forces 13 101 10 [1,9,8,0,3,0,4,6,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step76389 : Forces 13 101 10 [1,0,8,9,3,0,4,6,0,0,5,2] [] Required := by
  refine priced 10002 [(370,p 0x1964c4a0624e4c831441881cc3162882),(186,p 0x1964b4a0524e4c831441881cc3162882),(370,p 0x1964b4a0524e448314398818c3162882),(555,p 0x294a0a1082),(741,p 0xa1082)] ?_
  decide +kernel

theorem step76390 : Forces 13 101 10 [1,0,8,0,3,9,4,6,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76391 : Forces 13 101 10 [1,0,8,0,3,0,4,6,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step213272 : Forces 13 101 12 [1,0,8,0,3,0,4,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step378795 : Forces 13 101 14 [1,11,8,0,3,0,4,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378796 : Forces 13 101 14 [1,11,8,13,3,0,4,6,0,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step378797 : Forces 13 101 14 [1,11,8,0,3,13,4,6,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step378798 : Forces 13 101 14 [1,11,8,0,3,0,4,6,13,9,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step305975 : Forces 13 101 13 [1,11,8,0,3,0,4,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step378795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378796⟩, True.intro⟩, step378797⟩, True.intro⟩, True.intro⟩, step378798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213273 : Forces 13 101 12 [1,11,8,0,3,0,4,6,0,9,5,2] [] Required := by
  refine advance 0 2 ?_ step305975
  decide +kernel

theorem step213274 : Forces 13 101 12 [1,0,8,11,3,0,4,6,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step213275 : Forces 13 101 12 [1,0,8,0,3,11,4,6,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step213276 : Forces 13 101 12 [1,0,8,0,3,0,4,6,11,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step136506 : Forces 13 101 11 [1,0,8,0,3,0,4,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step213272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213273⟩, True.intro⟩, step213274⟩, True.intro⟩, step213275⟩, True.intro⟩, True.intro⟩, step213276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76392 : Forces 13 101 10 [1,0,8,0,3,0,4,6,0,9,5,2] [] Required := by
  refine advance 6 8 ?_ step136506
  decide +kernel

theorem step36013 : Forces 13 101 9 [1,0,8,0,3,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step76387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76388⟩, True.intro⟩, step76389⟩, True.intro⟩, step76390⟩, True.intro⟩, True.intro⟩, step76391⟩, step76392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36014 : Forces 13 101 9 [1,0,0,8,3,0,4,6,0,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step36015 : Forces 13 101 9 [1,0,0,0,3,8,4,6,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step36016 : Forces 13 101 9 [1,0,0,0,3,0,4,6,8,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step76393 : Forces 13 101 10 [1,0,0,0,3,0,4,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step76394 : Forces 13 101 10 [1,9,0,0,3,0,4,6,0,8,5,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step213277 : Forces 13 101 12 [1,0,9,0,3,0,4,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419324 : Forces 13 101 15 [1,11,9,0,3,0,4,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446915 : Forces 13 101 17 [1,11,9,14,3,0,4,6,0,8,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446916 : Forces 13 101 17 [1,11,9,14,3,16,4,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step446917 : Forces 13 101 17 [1,11,9,14,3,0,4,6,16,8,5,2] [] Required := by
  refine collision 1 5 7 12 37 ?_
  decide +kernel

theorem step438961 : Forces 13 101 16 [1,11,9,14,3,0,4,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step446915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446916⟩, True.intro⟩, True.intro⟩, step446917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419325 : Forces 13 101 15 [1,11,9,14,3,0,4,6,0,8,5,2] [] Required := by
  refine advance 9 12 ?_ step438961
  decide +kernel

theorem step419326 : Forces 13 101 15 [1,11,9,0,3,14,4,6,0,8,5,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step419327 : Forces 13 101 15 [1,11,9,0,3,0,4,6,14,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step378799 : Forces 13 101 14 [1,11,9,0,3,0,4,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step419324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419325⟩, True.intro⟩, step419326⟩, True.intro⟩, True.intro⟩, step419327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305976 : Forces 13 101 13 [1,11,9,0,3,0,4,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step378799
  decide +kernel

theorem step213278 : Forces 13 101 12 [1,11,9,0,3,0,4,6,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step305976
  decide +kernel

theorem step213279 : Forces 13 101 12 [1,0,9,11,3,0,4,6,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831441881cc3162882),(834,p 0x18c60a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step213280 : Forces 13 101 12 [1,0,9,0,3,11,4,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step213281 : Forces 13 101 12 [1,0,9,0,3,0,4,6,11,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step136507 : Forces 13 101 11 [1,0,9,0,3,0,4,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step213277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213278⟩, True.intro⟩, step213279⟩, True.intro⟩, step213280⟩, True.intro⟩, True.intro⟩, step213281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76395 : Forces 13 101 10 [1,0,9,0,3,0,4,6,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step136507
  decide +kernel

theorem step76396 : Forces 13 101 10 [1,0,0,9,3,0,4,6,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883107962882),(167,p 0x44731438a1082),(667,p 0x38a1082)] ?_
  decide +kernel

theorem step76397 : Forces 13 101 10 [1,0,0,0,3,9,4,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step76398 : Forces 13 101 10 [1,0,0,0,3,0,4,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step36017 : Forces 13 101 9 [1,0,0,0,3,0,4,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step76393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76394⟩, step76395⟩, step76396⟩, True.intro⟩, step76397⟩, True.intro⟩, True.intro⟩, step76398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16115 : Forces 13 101 8 [1,0,0,0,3,0,4,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step36011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36012⟩, step36013⟩, step36014⟩, True.intro⟩, step36015⟩, True.intro⟩, True.intro⟩, step36016⟩, step36017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7405 : Forces 13 101 7 [1,0,0,0,3,0,4,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16115
  decide +kernel

end Pure13L101
