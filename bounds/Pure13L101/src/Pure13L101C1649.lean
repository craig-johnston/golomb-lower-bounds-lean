import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42801 : Forces 13 101 9 [1,0,6,0,7,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step151321 : Forces 13 101 11 [1,8,6,0,7,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step151322 : Forces 13 101 11 [1,8,6,10,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step151323 : Forces 13 101 11 [1,8,6,0,7,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step151324 : Forces 13 101 11 [1,8,6,0,7,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step231326 : Forces 13 101 12 [1,8,6,0,7,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step231327 : Forces 13 101 12 [1,8,6,11,7,0,4,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step231328 : Forces 13 101 12 [1,8,6,0,7,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step231329 : Forces 13 101 12 [1,8,6,0,7,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step231330 : Forces 13 101 12 [1,8,6,0,7,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step151325 : Forces 13 101 11 [1,8,6,0,7,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231327⟩, True.intro⟩, step231328⟩, True.intro⟩, step231329⟩, True.intro⟩, step231330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151326 : Forces 13 101 11 [1,8,6,0,7,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88790 : Forces 13 101 10 [1,8,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151322⟩, True.intro⟩, step151323⟩, True.intro⟩, step151324⟩, step151325⟩, step151326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42802 : Forces 13 101 9 [1,8,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88790
  decide +kernel

theorem step88791 : Forces 13 101 10 [1,0,6,8,7,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step88792 : Forces 13 101 10 [1,9,6,8,7,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step88793 : Forces 13 101 10 [1,0,6,8,7,9,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step151327 : Forces 13 101 11 [1,0,6,8,7,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151328 : Forces 13 101 11 [1,10,6,8,7,0,4,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step151329 : Forces 13 101 11 [1,0,6,8,7,10,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151330 : Forces 13 101 11 [1,0,6,8,7,0,4,9,10,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a48c520628e4c831441881cc3162882),(833,p 0x19314922398a18c4162882)] ?_
  decide +kernel

theorem step151331 : Forces 13 101 11 [1,0,6,8,7,0,4,9,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step88794 : Forces 13 101 10 [1,0,6,8,7,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151329⟩, True.intro⟩, True.intro⟩, step151330⟩, step151331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88795 : Forces 13 101 10 [1,0,6,8,7,0,4,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step88796 : Forces 13 101 10 [1,0,6,8,7,0,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42803 : Forces 13 101 9 [1,0,6,8,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88793⟩, True.intro⟩, step88794⟩, step88795⟩, step88796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88797 : Forces 13 101 10 [1,0,6,0,7,8,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88798 : Forces 13 101 10 [1,9,6,0,7,8,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step88799 : Forces 13 101 10 [1,0,6,9,7,8,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step88800 : Forces 13 101 10 [1,0,6,0,7,8,4,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step151332 : Forces 13 101 11 [1,0,6,0,7,8,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step392095 : Forces 13 101 14 [1,10,6,0,7,8,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392096 : Forces 13 101 14 [1,10,6,13,7,8,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step392097 : Forces 13 101 14 [1,10,6,0,7,8,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step392098 : Forces 13 101 14 [1,10,6,0,7,8,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325651 : Forces 13 101 13 [1,10,6,0,7,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step392095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392097⟩, True.intro⟩, step392098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231331 : Forces 13 101 12 [1,10,6,0,7,8,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325651
  decide +kernel

theorem step151333 : Forces 13 101 11 [1,10,6,0,7,8,4,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231331
  decide +kernel

theorem step151334 : Forces 13 101 11 [1,0,6,10,7,8,4,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151335 : Forces 13 101 11 [1,0,6,0,7,8,4,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step151336 : Forces 13 101 11 [1,0,6,0,7,8,4,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step88801 : Forces 13 101 10 [1,0,6,0,7,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151333⟩, True.intro⟩, step151334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151335⟩, True.intro⟩, step151336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88802 : Forces 13 101 10 [1,0,6,0,7,8,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42804 : Forces 13 101 9 [1,0,6,0,7,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88798⟩, True.intro⟩, step88799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88800⟩, step88801⟩, step88802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88803 : Forces 13 101 10 [1,0,6,0,7,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step231332 : Forces 13 101 12 [1,9,6,0,7,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step392099 : Forces 13 101 14 [1,9,6,11,7,0,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392100 : Forces 13 101 14 [1,9,6,11,7,13,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step427084 : Forces 13 101 15 [1,9,6,11,7,0,4,8,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427085 : Forces 13 101 15 [1,9,6,11,7,14,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step427086 : Forces 13 101 15 [1,9,6,11,7,0,4,8,13,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step392101 : Forces 13 101 14 [1,9,6,11,7,0,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step427084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392102 : Forces 13 101 14 [1,9,6,11,7,0,4,8,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325652 : Forces 13 101 13 [1,9,6,11,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step392099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392100⟩, True.intro⟩, True.intro⟩, step392101⟩, step392102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231333 : Forces 13 101 12 [1,9,6,11,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325652
  decide +kernel

theorem step231334 : Forces 13 101 12 [1,9,6,0,7,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step392103 : Forces 13 101 14 [1,9,6,0,7,0,4,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392104 : Forces 13 101 14 [1,9,6,13,7,0,4,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step427087 : Forces 13 101 15 [1,9,6,0,7,13,4,8,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427088 : Forces 13 101 15 [1,9,6,14,7,13,4,8,11,0,3,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step427089 : Forces 13 101 15 [1,9,6,0,7,13,4,8,11,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392105 : Forces 13 101 14 [1,9,6,0,7,13,4,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step427087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392106 : Forces 13 101 14 [1,9,6,0,7,0,4,8,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325653 : Forces 13 101 13 [1,9,6,0,7,0,4,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step392103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392104⟩, True.intro⟩, step392105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231335 : Forces 13 101 12 [1,9,6,0,7,0,4,8,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325653
  decide +kernel

theorem step231336 : Forces 13 101 12 [1,9,6,0,7,0,4,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151337 : Forces 13 101 11 [1,9,6,0,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231333⟩, True.intro⟩, step231334⟩, True.intro⟩, True.intro⟩, step231335⟩, step231336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88804 : Forces 13 101 10 [1,9,6,0,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151337
  decide +kernel

theorem step151338 : Forces 13 101 11 [1,0,6,9,7,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151339 : Forces 13 101 11 [1,10,6,9,7,0,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step151340 : Forces 13 101 11 [1,0,6,9,7,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step151341 : Forces 13 101 11 [1,0,6,9,7,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151342 : Forces 13 101 11 [1,0,6,9,7,0,4,8,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88805 : Forces 13 101 10 [1,0,6,9,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151340⟩, True.intro⟩, True.intro⟩, step151341⟩, step151342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88806 : Forces 13 101 10 [1,0,6,0,7,9,4,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e25261292911c83162882),(1,p 0x653252812938b10830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step151343 : Forces 13 101 11 [1,0,6,0,7,0,4,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step151344 : Forces 13 101 11 [1,10,6,0,7,0,4,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step151345 : Forces 13 101 11 [1,0,6,10,7,0,4,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step151346 : Forces 13 101 11 [1,0,6,0,7,10,4,8,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step151347 : Forces 13 101 11 [1,0,6,0,7,0,4,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step88807 : Forces 13 101 10 [1,0,6,0,7,0,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step151343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151344⟩, True.intro⟩, step151345⟩, True.intro⟩, step151346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88808 : Forces 13 101 10 [1,0,6,0,7,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42805 : Forces 13 101 9 [1,0,6,0,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88804⟩, True.intro⟩, step88805⟩, True.intro⟩, step88806⟩, True.intro⟩, True.intro⟩, step88807⟩, step88808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88809 : Forces 13 101 10 [1,0,6,0,7,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step231337 : Forces 13 101 12 [1,9,6,0,7,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325654 : Forces 13 101 13 [1,9,6,11,7,0,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325655 : Forces 13 101 13 [1,9,6,11,7,12,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325656 : Forces 13 101 13 [1,9,6,11,7,0,4,12,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step325657 : Forces 13 101 13 [1,9,6,11,7,0,4,0,8,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231338 : Forces 13 101 12 [1,9,6,11,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325655⟩, True.intro⟩, step325656⟩, True.intro⟩, step325657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231339 : Forces 13 101 12 [1,9,6,0,7,11,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step231340 : Forces 13 101 12 [1,9,6,0,7,0,4,11,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231341 : Forces 13 101 12 [1,9,6,0,7,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151348 : Forces 13 101 11 [1,9,6,0,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231338⟩, True.intro⟩, step231339⟩, True.intro⟩, step231340⟩, True.intro⟩, step231341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88810 : Forces 13 101 10 [1,9,6,0,7,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151348
  decide +kernel

theorem step151349 : Forces 13 101 11 [1,0,6,9,7,0,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step151350 : Forces 13 101 11 [1,10,6,9,7,0,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step151351 : Forces 13 101 11 [1,0,6,9,7,10,4,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151352 : Forces 13 101 11 [1,0,6,9,7,0,4,10,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151353 : Forces 13 101 11 [1,0,6,9,7,0,4,0,8,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88811 : Forces 13 101 10 [1,0,6,9,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151351⟩, True.intro⟩, step151352⟩, True.intro⟩, step151353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151354 : Forces 13 101 11 [1,0,6,0,7,9,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151355 : Forces 13 101 11 [1,10,6,0,7,9,4,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step151356 : Forces 13 101 11 [1,0,6,10,7,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step151357 : Forces 13 101 11 [1,0,6,0,7,9,4,10,8,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151358 : Forces 13 101 11 [1,0,6,0,7,9,4,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88812 : Forces 13 101 10 [1,0,6,0,7,9,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151355⟩, True.intro⟩, step151356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151357⟩, True.intro⟩, step151358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151359 : Forces 13 101 11 [1,0,6,0,7,0,4,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step151360 : Forces 13 101 11 [1,10,6,0,7,0,4,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step151361 : Forces 13 101 11 [1,0,6,10,7,0,4,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step151362 : Forces 13 101 11 [1,0,6,0,7,10,4,9,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step151363 : Forces 13 101 11 [1,0,6,0,7,0,4,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88813 : Forces 13 101 10 [1,0,6,0,7,0,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step151359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151360⟩, True.intro⟩, step151361⟩, True.intro⟩, step151362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88814 : Forces 13 101 10 [1,0,6,0,7,0,4,0,8,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step42806 : Forces 13 101 9 [1,0,6,0,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88810⟩, True.intro⟩, step88811⟩, True.intro⟩, step88812⟩, True.intro⟩, step88813⟩, True.intro⟩, step88814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88815 : Forces 13 101 10 [1,0,6,0,7,0,4,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step88816 : Forces 13 101 10 [1,9,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xba2420e1cc6162106),(1,p 0x2689083873182108)] ?_
  decide +kernel

theorem step88817 : Forces 13 101 10 [1,0,6,9,7,0,4,0,0,8,3,2] [] Required := by
  refine priced 9998 [(517,p 0xcb2620e44831439881cc3162882),(345,p 0x653250722398a18c4122082),(172,p 0x32992838f1cc5122082),(690,p 0x26890838f18c50e1882)] ?_
  decide +kernel

theorem step88818 : Forces 13 101 10 [1,0,6,0,7,9,4,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step88819 : Forces 13 101 10 [1,0,6,0,7,0,4,9,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step88820 : Forces 13 101 10 [1,0,6,0,7,0,4,0,9,8,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42807 : Forces 13 101 9 [1,0,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step88815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88816⟩, True.intro⟩, step88817⟩, True.intro⟩, step88818⟩, True.intro⟩, step88819⟩, step88820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19248 : Forces 13 101 8 [1,0,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42802⟩, True.intro⟩, step42803⟩, True.intro⟩, step42804⟩, True.intro⟩, step42805⟩, step42806⟩, step42807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42808 : Forces 13 101 9 [1,0,6,0,0,7,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step151364 : Forces 13 101 11 [1,8,6,0,0,7,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step151365 : Forces 13 101 11 [1,8,6,10,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x154c8420294a)] ?_
  decide +kernel

theorem step151366 : Forces 13 101 11 [1,8,6,0,10,7,4,0,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x174d12107122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step151367 : Forces 13 101 11 [1,8,6,0,0,7,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step325658 : Forces 13 101 13 [1,8,6,0,0,7,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392107 : Forces 13 101 14 [1,8,6,12,0,7,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step448704 : Forces 13 101 17 [1,8,6,12,13,7,4,0,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step448705 : Forces 13 101 17 [1,8,6,12,13,7,4,16,10,0,3,2] [] Required := by
  refine collision 1 4 7 9 26 ?_
  decide +kernel

theorem step448706 : Forces 13 101 17 [1,8,6,12,13,7,4,0,10,16,3,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step442548 : Forces 13 101 16 [1,8,6,12,13,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step448704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448705⟩, True.intro⟩, step448706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427090 : Forces 13 101 15 [1,8,6,12,13,7,4,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442548
  decide +kernel

theorem step392108 : Forces 13 101 14 [1,8,6,12,13,7,4,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427090
  decide +kernel

theorem step392109 : Forces 13 101 14 [1,8,6,12,0,7,4,13,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step392110 : Forces 13 101 14 [1,8,6,12,0,7,4,0,10,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325659 : Forces 13 101 13 [1,8,6,12,0,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step392107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392108⟩, True.intro⟩, True.intro⟩, step392109⟩, True.intro⟩, step392110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392111 : Forces 13 101 14 [1,8,6,0,12,7,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392112 : Forces 13 101 14 [1,8,6,13,12,7,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step392113 : Forces 13 101 14 [1,8,6,0,12,7,4,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step392114 : Forces 13 101 14 [1,8,6,0,12,7,4,0,10,13,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step325660 : Forces 13 101 13 [1,8,6,0,12,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step392111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392113⟩, True.intro⟩, step392114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325661 : Forces 13 101 13 [1,8,6,0,0,7,4,12,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step325662 : Forces 13 101 13 [1,8,6,0,0,7,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step231342 : Forces 13 101 12 [1,8,6,0,0,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325659⟩, step325660⟩, True.intro⟩, True.intro⟩, step325661⟩, True.intro⟩, step325662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151368 : Forces 13 101 11 [1,8,6,0,0,7,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231342
  decide +kernel

theorem step151369 : Forces 13 101 11 [1,8,6,0,0,7,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88821 : Forces 13 101 10 [1,8,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151365⟩, step151366⟩, True.intro⟩, True.intro⟩, step151367⟩, step151368⟩, step151369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42809 : Forces 13 101 9 [1,8,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88821
  decide +kernel

theorem step88822 : Forces 13 101 10 [1,0,6,8,0,7,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88823 : Forces 13 101 10 [1,9,6,8,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6594c941c420c3c62902946),(1,p 0x329a6420e21061a2948),(1,p 0x4a52)] ?_
  decide +kernel

theorem step88824 : Forces 13 101 10 [1,0,6,8,9,7,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step151370 : Forces 13 101 11 [1,0,6,8,0,7,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151371 : Forces 13 101 11 [1,10,6,8,0,7,4,9,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151372 : Forces 13 101 11 [1,0,6,8,10,7,4,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151373 : Forces 13 101 11 [1,0,6,8,0,7,4,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step151374 : Forces 13 101 11 [1,0,6,8,0,7,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88825 : Forces 13 101 10 [1,0,6,8,0,7,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151371⟩, True.intro⟩, True.intro⟩, step151372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151373⟩, step151374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88826 : Forces 13 101 10 [1,0,6,8,0,7,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88827 : Forces 13 101 10 [1,0,6,8,0,7,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42810 : Forces 13 101 9 [1,0,6,8,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88823⟩, True.intro⟩, True.intro⟩, step88824⟩, True.intro⟩, True.intro⟩, step88825⟩, step88826⟩, step88827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88828 : Forces 13 101 10 [1,0,6,0,8,7,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88829 : Forces 13 101 10 [1,9,6,0,8,7,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step88830 : Forces 13 101 10 [1,0,6,9,8,7,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step88831 : Forces 13 101 10 [1,0,6,0,8,7,4,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step151375 : Forces 13 101 11 [1,0,6,0,8,7,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151376 : Forces 13 101 11 [1,10,6,0,8,7,4,0,9,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151377 : Forces 13 101 11 [1,0,6,10,8,7,4,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151378 : Forces 13 101 11 [1,0,6,0,8,7,4,10,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step151379 : Forces 13 101 11 [1,0,6,0,8,7,4,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step88832 : Forces 13 101 10 [1,0,6,0,8,7,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151376⟩, True.intro⟩, step151377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151378⟩, True.intro⟩, step151379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88833 : Forces 13 101 10 [1,0,6,0,8,7,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42811 : Forces 13 101 9 [1,0,6,0,8,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88829⟩, True.intro⟩, step88830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88831⟩, step88832⟩, step88833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88834 : Forces 13 101 10 [1,0,6,0,0,7,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step88835 : Forces 13 101 10 [1,9,6,0,0,7,4,8,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step151380 : Forces 13 101 11 [1,0,6,9,0,7,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151381 : Forces 13 101 11 [1,10,6,9,0,7,4,8,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151382 : Forces 13 101 11 [1,0,6,9,10,7,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step151383 : Forces 13 101 11 [1,0,6,9,0,7,4,8,10,0,3,2] [] Required := by
  refine priced 9998 [(526,p 0xc98a48c520628e314626414820a31a3082),(1053,p 0x5a9414a50e1882),(263,p 0xa1082)] ?_
  decide +kernel

theorem step151384 : Forces 13 101 11 [1,0,6,9,0,7,4,8,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88836 : Forces 13 101 10 [1,0,6,9,0,7,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151381⟩, True.intro⟩, True.intro⟩, step151382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151383⟩, step151384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88837 : Forces 13 101 10 [1,0,6,0,9,7,4,8,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step88838 : Forces 13 101 10 [1,0,6,0,0,7,4,8,9,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0x19314918a40c51c628c4d320831a3082),(1250,p 0x629434910830e1882),(416,p 0x10840a1082)] ?_
  decide +kernel

theorem step88839 : Forces 13 101 10 [1,0,6,0,0,7,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42812 : Forces 13 101 9 [1,0,6,0,0,7,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88835⟩, True.intro⟩, step88836⟩, step88837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88838⟩, step88839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88840 : Forces 13 101 10 [1,0,6,0,0,7,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step325663 : Forces 13 101 13 [1,9,6,0,0,7,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392115 : Forces 13 101 14 [1,9,6,12,0,7,4,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step427091 : Forces 13 101 15 [1,9,6,12,13,7,4,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427092 : Forces 13 101 15 [1,9,6,12,13,7,4,14,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step427093 : Forces 13 101 15 [1,9,6,12,13,7,4,0,8,14,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step392116 : Forces 13 101 14 [1,9,6,12,13,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step427091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427092⟩, True.intro⟩, step427093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427094 : Forces 13 101 15 [1,9,6,12,0,7,4,13,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427095 : Forces 13 101 15 [1,9,6,12,14,7,4,13,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step427096 : Forces 13 101 15 [1,9,6,12,0,7,4,13,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step392117 : Forces 13 101 14 [1,9,6,12,0,7,4,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step427094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392118 : Forces 13 101 14 [1,9,6,12,0,7,4,0,8,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325664 : Forces 13 101 13 [1,9,6,12,0,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step392115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392116⟩, True.intro⟩, True.intro⟩, step392117⟩, True.intro⟩, step392118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392119 : Forces 13 101 14 [1,9,6,0,12,7,4,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392120 : Forces 13 101 14 [1,9,6,13,12,7,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step427097 : Forces 13 101 15 [1,9,6,0,12,7,4,13,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427098 : Forces 13 101 15 [1,9,6,14,12,7,4,13,8,0,3,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step427099 : Forces 13 101 15 [1,9,6,0,12,7,4,13,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392121 : Forces 13 101 14 [1,9,6,0,12,7,4,13,8,0,3,2] [] Required := by
  refine splitGap ?_ step427097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392122 : Forces 13 101 14 [1,9,6,0,12,7,4,0,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325665 : Forces 13 101 13 [1,9,6,0,12,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step392119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392121⟩, True.intro⟩, step392122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325666 : Forces 13 101 13 [1,9,6,0,0,7,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step325667 : Forces 13 101 13 [1,9,6,0,0,7,4,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step231343 : Forces 13 101 12 [1,9,6,0,0,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325664⟩, step325665⟩, True.intro⟩, True.intro⟩, step325666⟩, True.intro⟩, step325667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151385 : Forces 13 101 11 [1,9,6,0,0,7,4,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231343
  decide +kernel

theorem step88841 : Forces 13 101 10 [1,9,6,0,0,7,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151385
  decide +kernel

theorem step88842 : Forces 13 101 10 [1,0,6,9,0,7,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step151386 : Forces 13 101 11 [1,0,6,0,9,7,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151387 : Forces 13 101 11 [1,10,6,0,9,7,4,0,8,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151388 : Forces 13 101 11 [1,0,6,10,9,7,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step151389 : Forces 13 101 11 [1,0,6,0,9,7,4,10,8,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151390 : Forces 13 101 11 [1,0,6,0,9,7,4,0,8,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0xb92838d14830e1882),(278,p 0x990838d14830e1882),(833,p 0x990838b14830e1882),(556,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step88843 : Forces 13 101 10 [1,0,6,0,9,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151387⟩, True.intro⟩, step151388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151389⟩, True.intro⟩, step151390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151391 : Forces 13 101 11 [1,0,6,0,0,7,4,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step151392 : Forces 13 101 11 [1,10,6,0,0,7,4,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step151393 : Forces 13 101 11 [1,0,6,10,0,7,4,9,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step151394 : Forces 13 101 11 [1,0,6,0,10,7,4,9,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step151395 : Forces 13 101 11 [1,0,6,0,0,7,4,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88844 : Forces 13 101 10 [1,0,6,0,0,7,4,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step151391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151392⟩, True.intro⟩, step151393⟩, step151394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88845 : Forces 13 101 10 [1,0,6,0,0,7,4,0,8,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42813 : Forces 13 101 9 [1,0,6,0,0,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88841⟩, True.intro⟩, step88842⟩, step88843⟩, True.intro⟩, True.intro⟩, step88844⟩, True.intro⟩, step88845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42814 : Forces 13 101 9 [1,0,6,0,0,7,4,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19249 : Forces 13 101 8 [1,0,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42809⟩, True.intro⟩, step42810⟩, step42811⟩, True.intro⟩, True.intro⟩, step42812⟩, step42813⟩, step42814⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
