import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36499 : Forces 13 101 9 [1,0,7,0,3,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step137338 : Forces 13 101 11 [1,8,7,0,3,0,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step137339 : Forces 13 101 11 [1,8,7,10,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step137340 : Forces 13 101 11 [1,8,7,0,3,10,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step137341 : Forces 13 101 11 [1,8,7,0,3,0,5,10,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step213971 : Forces 13 101 12 [1,8,7,0,3,0,5,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213972 : Forces 13 101 12 [1,8,7,11,3,0,5,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step213973 : Forces 13 101 12 [1,8,7,0,3,11,5,0,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step213974 : Forces 13 101 12 [1,8,7,0,3,0,5,11,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step213975 : Forces 13 101 12 [1,8,7,0,3,0,5,0,10,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step137342 : Forces 13 101 11 [1,8,7,0,3,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step213971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213972⟩, True.intro⟩, step213973⟩, True.intro⟩, step213974⟩, True.intro⟩, step213975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137343 : Forces 13 101 11 [1,8,7,0,3,0,5,0,0,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step77174 : Forces 13 101 10 [1,8,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step137338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137339⟩, True.intro⟩, step137340⟩, True.intro⟩, step137341⟩, step137342⟩, step137343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36500 : Forces 13 101 9 [1,8,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77174
  decide +kernel

theorem step36501 : Forces 13 101 9 [1,0,7,8,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2520e44831439881cc3162882)] ?_
  decide +kernel

theorem step77175 : Forces 13 101 10 [1,0,7,0,3,8,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step77176 : Forces 13 101 10 [1,9,7,0,3,8,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step77177 : Forces 13 101 10 [1,0,7,9,3,8,5,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 16 ?_
  decide +kernel

theorem step77178 : Forces 13 101 10 [1,0,7,0,3,8,5,9,0,0,4,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step137344 : Forces 13 101 11 [1,0,7,0,3,8,5,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137345 : Forces 13 101 11 [1,10,7,0,3,8,5,0,9,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step137346 : Forces 13 101 11 [1,0,7,10,3,8,5,0,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step137347 : Forces 13 101 11 [1,0,7,0,3,8,5,10,9,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x326292314814a38f1c831a3082),(1177,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step137348 : Forces 13 101 11 [1,0,7,0,3,8,5,0,9,10,4,2] [] Required := by
  refine collision 4 7 9 12 16 ?_
  decide +kernel

theorem step77179 : Forces 13 101 10 [1,0,7,0,3,8,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step137344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137345⟩, True.intro⟩, step137346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137347⟩, True.intro⟩, step137348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77180 : Forces 13 101 10 [1,0,7,0,3,8,5,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step36502 : Forces 13 101 9 [1,0,7,0,3,8,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step77175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77176⟩, True.intro⟩, step77177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77178⟩, step77179⟩, step77180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77181 : Forces 13 101 10 [1,0,7,0,3,0,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step213976 : Forces 13 101 12 [1,9,7,0,3,0,5,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213977 : Forces 13 101 12 [1,9,7,11,3,0,5,8,0,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step213978 : Forces 13 101 12 [1,9,7,0,3,11,5,8,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step306520 : Forces 13 101 13 [1,9,7,0,3,0,5,8,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306521 : Forces 13 101 13 [1,9,7,12,3,0,5,8,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step306522 : Forces 13 101 13 [1,9,7,0,3,12,5,8,11,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step306523 : Forces 13 101 13 [1,9,7,0,3,0,5,8,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step213979 : Forces 13 101 12 [1,9,7,0,3,0,5,8,11,0,4,2] [] Required := by
  refine splitGap ?_ step306520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306521⟩, True.intro⟩, step306522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213980 : Forces 13 101 12 [1,9,7,0,3,0,5,8,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137349 : Forces 13 101 11 [1,9,7,0,3,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step213976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213977⟩, True.intro⟩, step213978⟩, True.intro⟩, True.intro⟩, step213979⟩, step213980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77182 : Forces 13 101 10 [1,9,7,0,3,0,5,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137349
  decide +kernel

theorem step77183 : Forces 13 101 10 [1,0,7,9,3,0,5,8,0,0,4,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a05a4e44831439881cc3162882),(187,p 0x1964a4a04a4e44831439881cc3162882),(313,p 0x1964a4a04a4e448314398818c3162882),(437,p 0xcb2525025271e398a18c4162882)] ?_
  decide +kernel

theorem step77184 : Forces 13 101 10 [1,0,7,0,3,9,5,8,0,0,4,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step77185 : Forces 13 101 10 [1,0,7,0,3,0,5,8,9,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step77186 : Forces 13 101 10 [1,0,7,0,3,0,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step36503 : Forces 13 101 9 [1,0,7,0,3,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step77181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77182⟩, True.intro⟩, step77183⟩, True.intro⟩, step77184⟩, True.intro⟩, True.intro⟩, step77185⟩, step77186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77187 : Forces 13 101 10 [1,0,7,0,3,0,5,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213981 : Forces 13 101 12 [1,9,7,0,3,0,5,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213982 : Forces 13 101 12 [1,9,7,11,3,0,5,0,8,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step213983 : Forces 13 101 12 [1,9,7,0,3,11,5,0,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step213984 : Forces 13 101 12 [1,9,7,0,3,0,5,11,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step213985 : Forces 13 101 12 [1,9,7,0,3,0,5,0,8,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137350 : Forces 13 101 11 [1,9,7,0,3,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step213981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213982⟩, True.intro⟩, step213983⟩, True.intro⟩, step213984⟩, True.intro⟩, step213985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77188 : Forces 13 101 10 [1,9,7,0,3,0,5,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137350
  decide +kernel

theorem step77189 : Forces 13 101 10 [1,0,7,9,3,0,5,0,8,0,4,2] [] Required := by
  refine priced 10004 [(89,p 0x19314932520e4c9314498820c31e3882),(655,p 0x19314932520e448314398818c3162882),(89,p 0x1931492a4a0e448314398818c3162882),(323,p 0xc98a49325071e398a18c4162882),(200,p 0x21080a1082)] ?_
  decide +kernel

theorem step137351 : Forces 13 101 11 [1,0,7,0,3,9,5,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137352 : Forces 13 101 11 [1,10,7,0,3,9,5,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step137353 : Forces 13 101 11 [1,0,7,10,3,9,5,0,8,0,4,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step137354 : Forces 13 101 11 [1,0,7,0,3,9,5,10,8,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x326292314814a38f1c831a3082),(1177,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step137355 : Forces 13 101 11 [1,0,7,0,3,9,5,0,8,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step77190 : Forces 13 101 10 [1,0,7,0,3,9,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step137351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137352⟩, True.intro⟩, step137353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137354⟩, True.intro⟩, step137355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77191 : Forces 13 101 10 [1,0,7,0,3,0,5,9,8,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step77192 : Forces 13 101 10 [1,0,7,0,3,0,5,0,8,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36504 : Forces 13 101 9 [1,0,7,0,3,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step77187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77188⟩, True.intro⟩, step77189⟩, True.intro⟩, step77190⟩, True.intro⟩, step77191⟩, True.intro⟩, step77192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77193 : Forces 13 101 10 [1,0,7,0,3,0,5,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step213986 : Forces 13 101 12 [1,9,7,0,3,0,5,0,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step213987 : Forces 13 101 12 [1,9,7,11,3,0,5,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step213988 : Forces 13 101 12 [1,9,7,0,3,11,5,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step213989 : Forces 13 101 12 [1,9,7,0,3,0,5,11,0,8,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step213990 : Forces 13 101 12 [1,9,7,0,3,0,5,0,11,8,4,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x990838f1cc5162106),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step137356 : Forces 13 101 11 [1,9,7,0,3,0,5,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step213986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213987⟩, True.intro⟩, step213988⟩, True.intro⟩, step213989⟩, step213990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77194 : Forces 13 101 10 [1,9,7,0,3,0,5,0,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step137356
  decide +kernel

theorem step77195 : Forces 13 101 10 [1,0,7,9,3,0,5,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step77196 : Forces 13 101 10 [1,0,7,0,3,9,5,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step77197 : Forces 13 101 10 [1,0,7,0,3,0,5,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step77198 : Forces 13 101 10 [1,0,7,0,3,0,5,0,9,8,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36505 : Forces 13 101 9 [1,0,7,0,3,0,5,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step77193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77194⟩, True.intro⟩, step77195⟩, True.intro⟩, step77196⟩, True.intro⟩, step77197⟩, step77198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16382 : Forces 13 101 8 [1,0,7,0,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step36499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36500⟩, True.intro⟩, step36501⟩, True.intro⟩, step36502⟩, True.intro⟩, step36503⟩, step36504⟩, step36505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36506 : Forces 13 101 9 [1,0,0,7,3,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step213991 : Forces 13 101 12 [1,8,0,7,3,0,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213992 : Forces 13 101 12 [1,8,11,7,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(224,p 0x32cb2620e4c83144188),(289,p 0x32caa4a0e4483144188),(833,p 0x32ca64a0e4473143188),(64,p 0x65344841c398c),(32,p 0x629444841c318c),(96,p 0x22420e)] ?_
  decide +kernel

theorem step213993 : Forces 13 101 12 [1,8,0,7,3,11,5,0,0,0,4,2] [] Required := by
  refine priced 10001 [(308,p 0x19659290712830941442083c618830c2),(461,p 0x196532507108308414420834518828c2),(1385,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step306524 : Forces 13 101 13 [1,8,0,7,3,0,5,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step306525 : Forces 13 101 13 [1,8,12,7,3,0,5,11,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step306526 : Forces 13 101 13 [1,8,0,7,3,12,5,11,0,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x32c98940a49c4a4c34518828c2),(172,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step379192 : Forces 13 101 14 [1,8,0,7,3,0,5,11,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step379193 : Forces 13 101 14 [1,8,13,7,3,0,5,11,12,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step379194 : Forces 13 101 14 [1,8,0,7,3,13,5,11,12,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step419541 : Forces 13 101 15 [1,8,0,7,3,0,5,11,12,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419542 : Forces 13 101 15 [1,8,14,7,3,0,5,11,12,13,4,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step419543 : Forces 13 101 15 [1,8,0,7,3,14,5,11,12,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step379195 : Forces 13 101 14 [1,8,0,7,3,0,5,11,12,13,4,2] [] Required := by
  refine splitGap ?_ step419541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419542⟩, True.intro⟩, True.intro⟩, step419543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306527 : Forces 13 101 13 [1,8,0,7,3,0,5,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step379192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379193⟩, True.intro⟩, True.intro⟩, step379194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306528 : Forces 13 101 13 [1,8,0,7,3,0,5,11,0,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step213994 : Forces 13 101 12 [1,8,0,7,3,0,5,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step306524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306525⟩, True.intro⟩, True.intro⟩, step306526⟩, True.intro⟩, True.intro⟩, step306527⟩, step306528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306529 : Forces 13 101 13 [1,8,0,7,3,0,5,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306530 : Forces 13 101 13 [1,8,12,7,3,0,5,0,11,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step379196 : Forces 13 101 14 [1,8,0,7,3,12,5,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379197 : Forces 13 101 14 [1,8,13,7,3,12,5,0,11,0,4,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step379198 : Forces 13 101 14 [1,8,0,7,3,12,5,13,11,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step379199 : Forces 13 101 14 [1,8,0,7,3,12,5,0,11,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step306531 : Forces 13 101 13 [1,8,0,7,3,12,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step379196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379198⟩, True.intro⟩, step379199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379200 : Forces 13 101 14 [1,8,0,7,3,0,5,12,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step379201 : Forces 13 101 14 [1,8,13,7,3,0,5,12,11,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step379202 : Forces 13 101 14 [1,8,0,7,3,13,5,12,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step379203 : Forces 13 101 14 [1,8,0,7,3,0,5,12,11,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step306532 : Forces 13 101 13 [1,8,0,7,3,0,5,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step379200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379201⟩, True.intro⟩, True.intro⟩, step379202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379204 : Forces 13 101 14 [1,8,0,7,3,0,5,0,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step379205 : Forces 13 101 14 [1,8,13,7,3,0,5,0,11,12,4,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step379206 : Forces 13 101 14 [1,8,0,7,3,13,5,0,11,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step379207 : Forces 13 101 14 [1,8,0,7,3,0,5,13,11,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step306533 : Forces 13 101 13 [1,8,0,7,3,0,5,0,11,12,4,2] [] Required := by
  refine splitGap ?_ step379204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379205⟩, True.intro⟩, True.intro⟩, step379206⟩, True.intro⟩, step379207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213995 : Forces 13 101 12 [1,8,0,7,3,0,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step306529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306530⟩, True.intro⟩, True.intro⟩, step306531⟩, True.intro⟩, step306532⟩, True.intro⟩, step306533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306534 : Forces 13 101 13 [1,8,0,7,3,0,5,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306535 : Forces 13 101 13 [1,8,12,7,3,0,5,0,0,11,4,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step306536 : Forces 13 101 13 [1,8,0,7,3,12,5,0,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step306537 : Forces 13 101 13 [1,8,0,7,3,0,5,12,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step379208 : Forces 13 101 14 [1,8,0,7,3,0,5,0,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step379209 : Forces 13 101 14 [1,8,13,7,3,0,5,0,12,11,4,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step379210 : Forces 13 101 14 [1,8,0,7,3,13,5,0,12,11,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step419544 : Forces 13 101 15 [1,8,0,7,3,0,5,13,12,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419545 : Forces 13 101 15 [1,8,14,7,3,0,5,13,12,11,4,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step419546 : Forces 13 101 15 [1,8,0,7,3,14,5,13,12,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step379211 : Forces 13 101 14 [1,8,0,7,3,0,5,13,12,11,4,2] [] Required := by
  refine splitGap ?_ step419544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419545⟩, True.intro⟩, True.intro⟩, step419546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306538 : Forces 13 101 13 [1,8,0,7,3,0,5,0,12,11,4,2] [] Required := by
  refine splitGap ?_ step379208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379209⟩, True.intro⟩, True.intro⟩, step379210⟩, True.intro⟩, step379211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213996 : Forces 13 101 12 [1,8,0,7,3,0,5,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step306534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306535⟩, True.intro⟩, True.intro⟩, step306536⟩, True.intro⟩, step306537⟩, step306538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137357 : Forces 13 101 11 [1,8,0,7,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step213991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213992⟩, True.intro⟩, True.intro⟩, step213993⟩, True.intro⟩, step213994⟩, step213995⟩, step213996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77199 : Forces 13 101 10 [1,8,0,7,3,0,5,0,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step137357
  decide +kernel

theorem step36507 : Forces 13 101 9 [1,8,0,7,3,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77199
  decide +kernel

theorem step36508 : Forces 13 101 9 [1,0,8,7,3,0,5,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2520e44831439881cc3162882)] ?_
  decide +kernel

theorem step36509 : Forces 13 101 9 [1,0,0,7,3,8,5,0,0,0,4,2] [] Required := by
  refine priced 10001 [(326,p 0x32cb2620e250612828841089e3882),(435,p 0x32ca64a0e21061082884107962882),(869,p 0x1955121070a1082)] ?_
  decide +kernel

theorem step36510 : Forces 13 101 9 [1,0,0,7,3,0,5,8,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step77200 : Forces 13 101 10 [1,0,0,7,3,0,5,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step77201 : Forces 13 101 10 [1,9,0,7,3,0,5,0,8,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step77202 : Forces 13 101 10 [1,0,9,7,3,0,5,0,8,0,4,2] [] Required := by
  refine priced 10004 [(89,p 0x19314932520e4c9314498820c31e3882),(655,p 0x19314932520e448314398818c3162882),(89,p 0x1931492a4a0e448314398818c3162882),(323,p 0xc98a49325071e398a18c4162882),(200,p 0x21080a1082)] ?_
  decide +kernel

theorem step77203 : Forces 13 101 10 [1,0,0,7,3,9,5,0,8,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x19314932520e250612828841079a3082),(109,p 0x3262924c841c58e1882),(217,p 0xc96a48942038a1082)] ?_
  decide +kernel

theorem step77204 : Forces 13 101 10 [1,0,0,7,3,0,5,9,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step77205 : Forces 13 101 10 [1,0,0,7,3,0,5,0,8,9,4,2] [] Required := by
  refine priced 10002 [(460,p 0x64c41c99062883107962882),(689,p 0x54941c78e62873105922082),(58,p 0x44841c78e628731048a1082),(1034,p 0xa1082)] ?_
  decide +kernel

theorem step36511 : Forces 13 101 9 [1,0,0,7,3,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step77200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77201⟩, step77202⟩, True.intro⟩, True.intro⟩, step77203⟩, True.intro⟩, step77204⟩, True.intro⟩, step77205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77206 : Forces 13 101 10 [1,0,0,7,3,0,5,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step77207 : Forces 13 101 10 [1,9,0,7,3,0,5,0,0,8,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step77208 : Forces 13 101 10 [1,0,9,7,3,0,5,0,0,8,4,2] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831439881cc3162882),(2,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step77209 : Forces 13 101 10 [1,0,0,7,3,9,5,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step77210 : Forces 13 101 10 [1,0,0,7,3,0,5,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step77211 : Forces 13 101 10 [1,0,0,7,3,0,5,0,9,8,4,2] [] Required := by
  refine priced 10002 [(460,p 0x64c41c99062883107962882),(689,p 0x54941c78e62873105922082),(58,p 0x44841c78e628731048a1082),(1034,p 0xa1082)] ?_
  decide +kernel

theorem step36512 : Forces 13 101 9 [1,0,0,7,3,0,5,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step77206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77207⟩, step77208⟩, True.intro⟩, True.intro⟩, step77209⟩, True.intro⟩, step77210⟩, step77211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16383 : Forces 13 101 8 [1,0,0,7,3,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step36506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36507⟩, step36508⟩, True.intro⟩, True.intro⟩, step36509⟩, True.intro⟩, step36510⟩, step36511⟩, step36512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16384 : Forces 13 101 8 [1,0,0,0,3,7,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x65964c41c520c25052279e3882),(1029,p 0x6594c941c420c21051e58e1882),(148,p 0x194d321071638e1882),(441,p 0x194d121071638e1882),(147,p 0x55321081238a1082),(735,p 0x94a438a1082)] ?_
  decide +kernel

theorem step36513 : Forces 13 101 9 [1,0,0,0,3,0,5,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step137358 : Forces 13 101 11 [1,8,0,0,3,0,5,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213997 : Forces 13 101 12 [1,8,10,0,3,0,5,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step379212 : Forces 13 101 14 [1,8,10,11,3,0,5,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step379213 : Forces 13 101 14 [1,8,10,11,3,13,5,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step439086 : Forces 13 101 16 [1,8,10,11,3,0,5,7,13,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step439087 : Forces 13 101 16 [1,8,10,11,3,15,5,7,13,0,4,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step439088 : Forces 13 101 16 [1,8,10,11,3,0,5,7,13,15,4,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step419547 : Forces 13 101 15 [1,8,10,11,3,0,5,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step439086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379214 : Forces 13 101 14 [1,8,10,11,3,0,5,7,13,0,4,2] [] Required := by
  refine advance 3 5 ?_ step419547
  decide +kernel

theorem step379215 : Forces 13 101 14 [1,8,10,11,3,0,5,7,0,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step306539 : Forces 13 101 13 [1,8,10,11,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step379212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379213⟩, True.intro⟩, True.intro⟩, step379214⟩, step379215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213998 : Forces 13 101 12 [1,8,10,11,3,0,5,7,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step306539
  decide +kernel

theorem step213999 : Forces 13 101 12 [1,8,10,0,3,11,5,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step214000 : Forces 13 101 12 [1,8,10,0,3,0,5,7,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step379216 : Forces 13 101 14 [1,8,10,0,3,0,5,7,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419548 : Forces 13 101 15 [1,8,10,13,3,0,5,7,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step419549 : Forces 13 101 15 [1,8,10,13,3,14,5,7,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step419550 : Forces 13 101 15 [1,8,10,13,3,0,5,7,14,11,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step379217 : Forces 13 101 14 [1,8,10,13,3,0,5,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step419548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419549⟩, True.intro⟩, True.intro⟩, step419550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379218 : Forces 13 101 14 [1,8,10,0,3,13,5,7,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step419551 : Forces 13 101 15 [1,8,10,0,3,0,5,7,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step419552 : Forces 13 101 15 [1,8,10,14,3,0,5,7,13,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step419553 : Forces 13 101 15 [1,8,10,0,3,14,5,7,13,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step379219 : Forces 13 101 14 [1,8,10,0,3,0,5,7,13,11,4,2] [] Required := by
  refine splitGap ?_ step419551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419552⟩, True.intro⟩, step419553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306540 : Forces 13 101 13 [1,8,10,0,3,0,5,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step379216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379217⟩, True.intro⟩, step379218⟩, True.intro⟩, True.intro⟩, step379219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214001 : Forces 13 101 12 [1,8,10,0,3,0,5,7,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step306540
  decide +kernel

theorem step137359 : Forces 13 101 11 [1,8,10,0,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step213997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213998⟩, True.intro⟩, step213999⟩, True.intro⟩, True.intro⟩, step214000⟩, step214001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214002 : Forces 13 101 12 [1,8,0,10,3,0,5,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419554 : Forces 13 101 15 [1,8,11,10,3,0,5,7,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step419555 : Forces 13 101 15 [1,8,11,10,3,14,5,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step419556 : Forces 13 101 15 [1,8,11,10,3,0,5,7,14,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step419557 : Forces 13 101 15 [1,8,11,10,3,0,5,7,0,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step379220 : Forces 13 101 14 [1,8,11,10,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step419554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419555⟩, True.intro⟩, True.intro⟩, step419556⟩, step419557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306541 : Forces 13 101 13 [1,8,11,10,3,0,5,7,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step379220
  decide +kernel

theorem step214003 : Forces 13 101 12 [1,8,11,10,3,0,5,7,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step306541
  decide +kernel

theorem step214004 : Forces 13 101 12 [1,8,0,10,3,11,5,7,0,0,4,2] [] Required := by
  refine priced 10004 [(541,p 0x65931281893894984a4a3c618830c2),(270,p 0x1964a4a04a4e2c518828c2),(540,p 0x6494a418c6)] ?_
  decide +kernel

theorem step214005 : Forces 13 101 12 [1,8,0,10,3,0,5,7,11,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step419558 : Forces 13 101 15 [1,8,0,10,3,0,5,7,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step446992 : Forces 13 101 17 [1,8,14,10,3,0,5,7,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446993 : Forces 13 101 17 [1,8,14,10,3,16,5,7,0,11,4,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step446994 : Forces 13 101 17 [1,8,14,10,3,0,5,7,16,11,4,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step439089 : Forces 13 101 16 [1,8,14,10,3,0,5,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step446992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446993⟩, True.intro⟩, True.intro⟩, step446994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419559 : Forces 13 101 15 [1,8,14,10,3,0,5,7,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439089
  decide +kernel

theorem step419560 : Forces 13 101 15 [1,8,0,10,3,14,5,7,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step419561 : Forces 13 101 15 [1,8,0,10,3,0,5,7,14,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step379221 : Forces 13 101 14 [1,8,0,10,3,0,5,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step419558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419559⟩, True.intro⟩, True.intro⟩, step419560⟩, True.intro⟩, True.intro⟩, step419561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306542 : Forces 13 101 13 [1,8,0,10,3,0,5,7,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step379221
  decide +kernel

theorem step214006 : Forces 13 101 12 [1,8,0,10,3,0,5,7,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step306542
  decide +kernel

theorem step137360 : Forces 13 101 11 [1,8,0,10,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step214002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214003⟩, True.intro⟩, True.intro⟩, step214004⟩, True.intro⟩, True.intro⟩, step214005⟩, step214006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137361 : Forces 13 101 11 [1,8,0,0,3,10,5,7,0,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step137362 : Forces 13 101 11 [1,8,0,0,3,0,5,7,10,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step214007 : Forces 13 101 12 [1,8,0,0,3,0,5,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step379222 : Forces 13 101 14 [1,8,11,0,3,0,5,7,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step379223 : Forces 13 101 14 [1,8,11,13,3,0,5,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step379224 : Forces 13 101 14 [1,8,11,0,3,13,5,7,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step379225 : Forces 13 101 14 [1,8,11,0,3,0,5,7,13,10,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step306543 : Forces 13 101 13 [1,8,11,0,3,0,5,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step379222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379223⟩, True.intro⟩, step379224⟩, True.intro⟩, True.intro⟩, step379225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214008 : Forces 13 101 12 [1,8,11,0,3,0,5,7,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step306543
  decide +kernel

theorem step214009 : Forces 13 101 12 [1,8,0,11,3,0,5,7,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step214010 : Forces 13 101 12 [1,8,0,0,3,11,5,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step214011 : Forces 13 101 12 [1,8,0,0,3,0,5,7,11,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step137363 : Forces 13 101 11 [1,8,0,0,3,0,5,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step214007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214008⟩, step214009⟩, True.intro⟩, step214010⟩, True.intro⟩, True.intro⟩, step214011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77212 : Forces 13 101 10 [1,8,0,0,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step137358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137359⟩, step137360⟩, True.intro⟩, step137361⟩, True.intro⟩, True.intro⟩, step137362⟩, step137363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36514 : Forces 13 101 9 [1,8,0,0,3,0,5,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77212
  decide +kernel

theorem step77213 : Forces 13 101 10 [1,0,8,0,3,0,5,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step214012 : Forces 13 101 12 [1,9,8,0,3,0,5,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step379226 : Forces 13 101 14 [1,9,8,11,3,0,5,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step379227 : Forces 13 101 14 [1,9,8,11,3,13,5,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step439090 : Forces 13 101 16 [1,9,8,11,3,0,5,7,13,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step439091 : Forces 13 101 16 [1,9,8,11,3,15,5,7,13,0,4,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step439092 : Forces 13 101 16 [1,9,8,11,3,0,5,7,13,15,4,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step419562 : Forces 13 101 15 [1,9,8,11,3,0,5,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step439090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379228 : Forces 13 101 14 [1,9,8,11,3,0,5,7,13,0,4,2] [] Required := by
  refine advance 3 5 ?_ step419562
  decide +kernel

theorem step379229 : Forces 13 101 14 [1,9,8,11,3,0,5,7,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step306544 : Forces 13 101 13 [1,9,8,11,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step379226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379227⟩, True.intro⟩, True.intro⟩, step379228⟩, step379229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214013 : Forces 13 101 12 [1,9,8,11,3,0,5,7,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step306544
  decide +kernel

theorem step214014 : Forces 13 101 12 [1,9,8,0,3,11,5,7,0,0,4,2] [] Required := by
  refine priced 10001 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908),(834,p 0x264a50)] ?_
  decide +kernel

theorem step214015 : Forces 13 101 12 [1,9,8,0,3,0,5,7,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step214016 : Forces 13 101 12 [1,9,8,0,3,0,5,7,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137364 : Forces 13 101 11 [1,9,8,0,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step214012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214013⟩, True.intro⟩, step214014⟩, True.intro⟩, True.intro⟩, step214015⟩, step214016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77214 : Forces 13 101 10 [1,9,8,0,3,0,5,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137364
  decide +kernel

theorem step77215 : Forces 13 101 10 [1,0,8,9,3,0,5,7,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step77216 : Forces 13 101 10 [1,0,8,0,3,9,5,7,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step77217 : Forces 13 101 10 [1,0,8,0,3,0,5,7,9,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step137365 : Forces 13 101 11 [1,0,8,0,3,0,5,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419563 : Forces 13 101 15 [1,10,8,0,3,0,5,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446995 : Forces 13 101 17 [1,10,8,14,3,0,5,7,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446996 : Forces 13 101 17 [1,10,8,14,3,16,5,7,0,9,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step446997 : Forces 13 101 17 [1,10,8,14,3,0,5,7,16,9,4,2] [] Required := by
  refine collision 2 5 8 10 25 ?_
  decide +kernel

theorem step439093 : Forces 13 101 16 [1,10,8,14,3,0,5,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step446995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446996⟩, True.intro⟩, True.intro⟩, step446997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419564 : Forces 13 101 15 [1,10,8,14,3,0,5,7,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step439093
  decide +kernel

theorem step419565 : Forces 13 101 15 [1,10,8,0,3,14,5,7,0,9,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step419566 : Forces 13 101 15 [1,10,8,0,3,0,5,7,14,9,4,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step379230 : Forces 13 101 14 [1,10,8,0,3,0,5,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step419563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419564⟩, True.intro⟩, step419565⟩, True.intro⟩, True.intro⟩, step419566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306545 : Forces 13 101 13 [1,10,8,0,3,0,5,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step379230
  decide +kernel

theorem step214017 : Forces 13 101 12 [1,10,8,0,3,0,5,7,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step306545
  decide +kernel

theorem step137366 : Forces 13 101 11 [1,10,8,0,3,0,5,7,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step214017
  decide +kernel

theorem step137367 : Forces 13 101 11 [1,0,8,10,3,0,5,7,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step137368 : Forces 13 101 11 [1,0,8,0,3,10,5,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step137369 : Forces 13 101 11 [1,0,8,0,3,0,5,7,10,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step77218 : Forces 13 101 10 [1,0,8,0,3,0,5,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step137365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137366⟩, True.intro⟩, step137367⟩, True.intro⟩, step137368⟩, True.intro⟩, True.intro⟩, step137369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36515 : Forces 13 101 9 [1,0,8,0,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step77213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77214⟩, True.intro⟩, step77215⟩, True.intro⟩, step77216⟩, True.intro⟩, True.intro⟩, step77217⟩, step77218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36516 : Forces 13 101 9 [1,0,0,8,3,0,5,7,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step36517 : Forces 13 101 9 [1,0,0,0,3,8,5,7,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32c98940c49c624c31252a9a24082),(1,p 0xca64a5025271a38e1882),(13,p 0x65325281638e1882),(1,p 0x55325281638a1082)] ?_
  decide +kernel

theorem step36518 : Forces 13 101 9 [1,0,0,0,3,0,5,7,8,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5922082),(1945,p 0x38a1082)] ?_
  decide +kernel

theorem step36519 : Forces 13 101 9 [1,0,0,0,3,0,5,7,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step16385 : Forces 13 101 8 [1,0,0,0,3,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step36513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36514⟩, step36515⟩, step36516⟩, True.intro⟩, step36517⟩, True.intro⟩, True.intro⟩, step36518⟩, step36519⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
