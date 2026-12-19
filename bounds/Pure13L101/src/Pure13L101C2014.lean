import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96990 : Forces 13 101 10 [3,1,0,0,8,0,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96991 : Forces 13 101 10 [3,1,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step162390 : Forces 13 101 11 [3,1,0,9,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step162391 : Forces 13 101 11 [3,1,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step248204 : Forces 13 101 12 [3,1,0,9,8,10,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step248205 : Forces 13 101 12 [3,1,11,9,8,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step248206 : Forces 13 101 12 [3,1,0,9,8,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step345002 : Forces 13 101 13 [3,1,0,9,8,10,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345003 : Forces 13 101 13 [3,1,12,9,8,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345004 : Forces 13 101 13 [3,1,0,9,8,10,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345005 : Forces 13 101 13 [3,1,0,9,8,10,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248207 : Forces 13 101 12 [3,1,0,9,8,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step345002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345004⟩, True.intro⟩, step345005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248208 : Forces 13 101 12 [3,1,0,9,8,10,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162392 : Forces 13 101 11 [3,1,0,9,8,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step248204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248206⟩, step248207⟩, step248208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248209 : Forces 13 101 12 [3,1,0,9,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248210 : Forces 13 101 12 [3,1,11,9,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e4473143188)] ?_
  decide +kernel

theorem step248211 : Forces 13 101 12 [3,1,0,9,8,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step345006 : Forces 13 101 13 [3,1,0,9,8,0,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345007 : Forces 13 101 13 [3,1,12,9,8,0,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401975 : Forces 13 101 14 [3,1,0,9,8,12,6,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401976 : Forces 13 101 14 [3,1,13,9,8,12,6,10,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step401977 : Forces 13 101 14 [3,1,0,9,8,12,6,10,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345008 : Forces 13 101 13 [3,1,0,9,8,12,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345009 : Forces 13 101 13 [3,1,0,9,8,0,6,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248212 : Forces 13 101 12 [3,1,0,9,8,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step345006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345007⟩, True.intro⟩, True.intro⟩, step345008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248213 : Forces 13 101 12 [3,1,0,9,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162393 : Forces 13 101 11 [3,1,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step248209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248210⟩, True.intro⟩, True.intro⟩, step248211⟩, True.intro⟩, True.intro⟩, step248212⟩, step248213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248214 : Forces 13 101 12 [3,1,0,9,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248215 : Forces 13 101 12 [3,1,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step248216 : Forces 13 101 12 [3,1,0,9,8,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step248217 : Forces 13 101 12 [3,1,0,9,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step345010 : Forces 13 101 13 [3,1,0,9,8,0,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step345011 : Forces 13 101 13 [3,1,12,9,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345012 : Forces 13 101 13 [3,1,0,9,8,12,6,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step345013 : Forces 13 101 13 [3,1,0,9,8,0,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248218 : Forces 13 101 12 [3,1,0,9,8,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step345010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345011⟩, True.intro⟩, True.intro⟩, step345012⟩, True.intro⟩, step345013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162394 : Forces 13 101 11 [3,1,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step248214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248215⟩, True.intro⟩, True.intro⟩, step248216⟩, True.intro⟩, step248217⟩, True.intro⟩, step248218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162395 : Forces 13 101 11 [3,1,0,9,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96992 : Forces 13 101 10 [3,1,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162391⟩, True.intro⟩, True.intro⟩, step162392⟩, True.intro⟩, step162393⟩, step162394⟩, step162395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162396 : Forces 13 101 11 [3,1,0,0,8,9,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step162397 : Forces 13 101 11 [3,1,10,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x19653250710830841478a41852082902),(1818,p 0x5d344841c2108),(1818,p 0x174c84202108),(1818,p 0x4c84202108),(1818,p 0x4a52)] ?_
  decide +kernel

theorem step248219 : Forces 13 101 12 [3,1,0,10,8,9,6,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step248220 : Forces 13 101 12 [3,1,11,10,8,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step248221 : Forces 13 101 12 [3,1,0,10,8,9,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step345014 : Forces 13 101 13 [3,1,0,10,8,9,6,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345015 : Forces 13 101 13 [3,1,12,10,8,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step345016 : Forces 13 101 13 [3,1,0,10,8,9,6,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step345017 : Forces 13 101 13 [3,1,0,10,8,9,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248222 : Forces 13 101 12 [3,1,0,10,8,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step345014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345016⟩, True.intro⟩, step345017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248223 : Forces 13 101 12 [3,1,0,10,8,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162398 : Forces 13 101 11 [3,1,0,10,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step248219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248221⟩, step248222⟩, step248223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248224 : Forces 13 101 12 [3,1,0,0,8,9,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248225 : Forces 13 101 12 [3,1,11,0,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345018 : Forces 13 101 13 [3,1,0,11,8,9,6,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345019 : Forces 13 101 13 [3,1,12,11,8,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345020 : Forces 13 101 13 [3,1,0,11,8,9,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345021 : Forces 13 101 13 [3,1,0,11,8,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248226 : Forces 13 101 12 [3,1,0,11,8,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step345018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345020⟩, step345021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345022 : Forces 13 101 13 [3,1,0,0,8,9,6,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345023 : Forces 13 101 13 [3,1,12,0,8,9,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step401978 : Forces 13 101 14 [3,1,0,12,8,9,6,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401979 : Forces 13 101 14 [3,1,13,12,8,9,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step401980 : Forces 13 101 14 [3,1,0,12,8,9,6,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345024 : Forces 13 101 13 [3,1,0,12,8,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345025 : Forces 13 101 13 [3,1,0,0,8,9,6,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248227 : Forces 13 101 12 [3,1,0,0,8,9,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step345022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345023⟩, step345024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248228 : Forces 13 101 12 [3,1,0,0,8,9,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162399 : Forces 13 101 11 [3,1,0,0,8,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step248224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248225⟩, step248226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248227⟩, step248228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248229 : Forces 13 101 12 [3,1,0,0,8,9,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step248230 : Forces 13 101 12 [3,1,11,0,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step345026 : Forces 13 101 13 [3,1,0,11,8,9,6,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345027 : Forces 13 101 13 [3,1,12,11,8,9,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step345028 : Forces 13 101 13 [3,1,0,11,8,9,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345029 : Forces 13 101 13 [3,1,0,11,8,9,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248231 : Forces 13 101 12 [3,1,0,11,8,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step345026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345028⟩, True.intro⟩, step345029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248232 : Forces 13 101 12 [3,1,0,0,8,9,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step345030 : Forces 13 101 13 [3,1,0,0,8,9,6,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step345031 : Forces 13 101 13 [3,1,12,0,8,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step401981 : Forces 13 101 14 [3,1,0,12,8,9,6,0,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401982 : Forces 13 101 14 [3,1,13,12,8,9,6,0,10,11,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step401983 : Forces 13 101 14 [3,1,0,12,8,9,6,13,10,11,5,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step345032 : Forces 13 101 13 [3,1,0,12,8,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step401981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345033 : Forces 13 101 13 [3,1,0,0,8,9,6,12,10,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step248233 : Forces 13 101 12 [3,1,0,0,8,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step345030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345031⟩, step345032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162400 : Forces 13 101 11 [3,1,0,0,8,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step248229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248230⟩, step248231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248232⟩, True.intro⟩, step248233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162401 : Forces 13 101 11 [3,1,0,0,8,9,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96993 : Forces 13 101 10 [3,1,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162397⟩, step162398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162399⟩, step162400⟩, step162401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162402 : Forces 13 101 11 [3,1,0,0,8,0,6,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step162403 : Forces 13 101 11 [3,1,10,0,8,0,6,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step248234 : Forces 13 101 12 [3,1,0,10,8,0,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248235 : Forces 13 101 12 [3,1,11,10,8,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345034 : Forces 13 101 13 [3,1,0,10,8,11,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345035 : Forces 13 101 13 [3,1,12,10,8,11,6,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step401984 : Forces 13 101 14 [3,1,0,10,8,11,6,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401985 : Forces 13 101 14 [3,1,13,10,8,11,6,9,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step401986 : Forces 13 101 14 [3,1,0,10,8,11,6,9,12,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step345036 : Forces 13 101 13 [3,1,0,10,8,11,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345037 : Forces 13 101 13 [3,1,0,10,8,11,6,9,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248236 : Forces 13 101 12 [3,1,0,10,8,11,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step345034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345036⟩, step345037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345038 : Forces 13 101 13 [3,1,0,10,8,0,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345039 : Forces 13 101 13 [3,1,12,10,8,0,6,9,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step345040 : Forces 13 101 13 [3,1,0,10,8,12,6,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step401987 : Forces 13 101 14 [3,1,0,10,8,0,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401988 : Forces 13 101 14 [3,1,13,10,8,0,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401989 : Forces 13 101 14 [3,1,0,10,8,13,6,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step345041 : Forces 13 101 13 [3,1,0,10,8,0,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401988⟩, True.intro⟩, True.intro⟩, step401989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248237 : Forces 13 101 12 [3,1,0,10,8,0,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step345038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345039⟩, True.intro⟩, True.intro⟩, step345040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248238 : Forces 13 101 12 [3,1,0,10,8,0,6,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162404 : Forces 13 101 11 [3,1,0,10,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step248234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248235⟩, True.intro⟩, True.intro⟩, step248236⟩, True.intro⟩, True.intro⟩, step248237⟩, step248238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248239 : Forces 13 101 12 [3,1,0,0,8,10,6,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248240 : Forces 13 101 12 [3,1,11,0,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345042 : Forces 13 101 13 [3,1,0,11,8,10,6,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345043 : Forces 13 101 13 [3,1,12,11,8,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step401990 : Forces 13 101 14 [3,1,0,11,8,10,6,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401991 : Forces 13 101 14 [3,1,13,11,8,10,6,9,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step401992 : Forces 13 101 14 [3,1,0,11,8,10,6,9,12,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step345044 : Forces 13 101 13 [3,1,0,11,8,10,6,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345045 : Forces 13 101 13 [3,1,0,11,8,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248241 : Forces 13 101 12 [3,1,0,11,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step345042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345044⟩, step345045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345046 : Forces 13 101 13 [3,1,0,0,8,10,6,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345047 : Forces 13 101 13 [3,1,12,0,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345048 : Forces 13 101 13 [3,1,0,12,8,10,6,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step401993 : Forces 13 101 14 [3,1,0,0,8,10,6,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step401994 : Forces 13 101 14 [3,1,13,0,8,10,6,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401995 : Forces 13 101 14 [3,1,0,13,8,10,6,9,11,12,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step345049 : Forces 13 101 13 [3,1,0,0,8,10,6,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401994⟩, step401995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248242 : Forces 13 101 12 [3,1,0,0,8,10,6,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step345046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345047⟩, step345048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248243 : Forces 13 101 12 [3,1,0,0,8,10,6,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162405 : Forces 13 101 11 [3,1,0,0,8,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step248239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248240⟩, step248241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248242⟩, step248243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248244 : Forces 13 101 12 [3,1,0,0,8,0,6,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248245 : Forces 13 101 12 [3,1,11,0,8,0,6,9,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step248246 : Forces 13 101 12 [3,1,0,11,8,0,6,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step248247 : Forces 13 101 12 [3,1,0,0,8,11,6,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step345050 : Forces 13 101 13 [3,1,0,0,8,0,6,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step345051 : Forces 13 101 13 [3,1,12,0,8,0,6,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step345052 : Forces 13 101 13 [3,1,0,12,8,0,6,9,10,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step345053 : Forces 13 101 13 [3,1,0,0,8,12,6,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step248248 : Forces 13 101 12 [3,1,0,0,8,0,6,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step345050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345051⟩, step345052⟩, True.intro⟩, step345053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162406 : Forces 13 101 11 [3,1,0,0,8,0,6,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step248244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248245⟩, step248246⟩, True.intro⟩, step248247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162407 : Forces 13 101 11 [3,1,0,0,8,0,6,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step96994 : Forces 13 101 10 [3,1,0,0,8,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162403⟩, step162404⟩, True.intro⟩, step162405⟩, True.intro⟩, True.intro⟩, step162406⟩, step162407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162408 : Forces 13 101 11 [3,1,0,0,8,0,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step345054 : Forces 13 101 13 [3,1,10,0,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step345055 : Forces 13 101 13 [3,1,10,12,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step401996 : Forces 13 101 14 [3,1,10,0,8,12,6,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step401997 : Forces 13 101 14 [3,1,10,13,8,12,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step444096 : Forces 13 101 16 [3,1,10,0,8,12,6,13,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444097 : Forces 13 101 16 [3,1,10,15,8,12,6,13,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step444098 : Forces 13 101 16 [3,1,10,0,8,12,6,13,9,15,5,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step431253 : Forces 13 101 15 [3,1,10,0,8,12,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step444096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401998 : Forces 13 101 14 [3,1,10,0,8,12,6,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431253
  decide +kernel

theorem step401999 : Forces 13 101 14 [3,1,10,0,8,12,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345056 : Forces 13 101 13 [3,1,10,0,8,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step401996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401998⟩, True.intro⟩, step401999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402000 : Forces 13 101 14 [3,1,10,0,8,0,6,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402001 : Forces 13 101 14 [3,1,10,13,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step402002 : Forces 13 101 14 [3,1,10,0,8,13,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step402003 : Forces 13 101 14 [3,1,10,0,8,0,6,12,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step345057 : Forces 13 101 13 [3,1,10,0,8,0,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step402000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402001⟩, True.intro⟩, step402002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402004 : Forces 13 101 14 [3,1,10,0,8,0,6,0,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step402005 : Forces 13 101 14 [3,1,10,13,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step402006 : Forces 13 101 14 [3,1,10,0,8,13,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step402007 : Forces 13 101 14 [3,1,10,0,8,0,6,13,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step345058 : Forces 13 101 13 [3,1,10,0,8,0,6,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step402004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402005⟩, True.intro⟩, step402006⟩, True.intro⟩, step402007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248249 : Forces 13 101 12 [3,1,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step345054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step345055⟩, True.intro⟩, step345056⟩, True.intro⟩, step345057⟩, True.intro⟩, step345058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162409 : Forces 13 101 11 [3,1,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step248249
  decide +kernel

theorem step248250 : Forces 13 101 12 [3,1,0,10,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248251 : Forces 13 101 12 [3,1,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step345059 : Forces 13 101 13 [3,1,0,10,8,11,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345060 : Forces 13 101 13 [3,1,12,10,8,11,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step345061 : Forces 13 101 13 [3,1,0,10,8,11,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step345062 : Forces 13 101 13 [3,1,0,10,8,11,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248252 : Forces 13 101 12 [3,1,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step345059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345061⟩, True.intro⟩, step345062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345063 : Forces 13 101 13 [3,1,0,10,8,0,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345064 : Forces 13 101 13 [3,1,12,10,8,0,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step345065 : Forces 13 101 13 [3,1,0,10,8,12,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step345066 : Forces 13 101 13 [3,1,0,10,8,0,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248253 : Forces 13 101 12 [3,1,0,10,8,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step345063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345064⟩, True.intro⟩, True.intro⟩, step345065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248254 : Forces 13 101 12 [3,1,0,10,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162410 : Forces 13 101 11 [3,1,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step248250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248251⟩, True.intro⟩, True.intro⟩, step248252⟩, True.intro⟩, step248253⟩, True.intro⟩, step248254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248255 : Forces 13 101 12 [3,1,0,0,8,10,6,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402008 : Forces 13 101 14 [3,1,11,0,8,10,6,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step402009 : Forces 13 101 14 [3,1,11,13,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step431254 : Forces 13 101 15 [3,1,11,0,8,10,6,13,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431255 : Forces 13 101 15 [3,1,11,14,8,10,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step431256 : Forces 13 101 15 [3,1,11,0,8,10,6,13,9,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step402010 : Forces 13 101 14 [3,1,11,0,8,10,6,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step431254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402011 : Forces 13 101 14 [3,1,11,0,8,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step345067 : Forces 13 101 13 [3,1,11,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step402008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402010⟩, True.intro⟩, step402011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248256 : Forces 13 101 12 [3,1,11,0,8,10,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345067
  decide +kernel

theorem step345068 : Forces 13 101 13 [3,1,0,11,8,10,6,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step345069 : Forces 13 101 13 [3,1,12,11,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345070 : Forces 13 101 13 [3,1,0,11,8,10,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345071 : Forces 13 101 13 [3,1,0,11,8,10,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248257 : Forces 13 101 12 [3,1,0,11,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step345068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345070⟩, True.intro⟩, step345071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345072 : Forces 13 101 13 [3,1,0,0,8,10,6,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345073 : Forces 13 101 13 [3,1,12,0,8,10,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step345074 : Forces 13 101 13 [3,1,0,12,8,10,6,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step345075 : Forces 13 101 13 [3,1,0,0,8,10,6,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248258 : Forces 13 101 12 [3,1,0,0,8,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step345072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345073⟩, step345074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248259 : Forces 13 101 12 [3,1,0,0,8,10,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162411 : Forces 13 101 11 [3,1,0,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step248255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248256⟩, step248257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248258⟩, True.intro⟩, step248259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248260 : Forces 13 101 12 [3,1,0,0,8,0,6,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step402012 : Forces 13 101 14 [3,1,11,0,8,0,6,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402013 : Forces 13 101 14 [3,1,11,13,8,0,6,10,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step402014 : Forces 13 101 14 [3,1,11,0,8,13,6,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step431257 : Forces 13 101 15 [3,1,11,0,8,0,6,10,9,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431258 : Forces 13 101 15 [3,1,11,14,8,0,6,10,9,13,5,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step431259 : Forces 13 101 15 [3,1,11,0,8,14,6,10,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step402015 : Forces 13 101 14 [3,1,11,0,8,0,6,10,9,13,5,2] [] Required := by
  refine splitGap ?_ step431257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431258⟩, True.intro⟩, step431259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345076 : Forces 13 101 13 [3,1,11,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step402012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402013⟩, True.intro⟩, step402014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248261 : Forces 13 101 12 [3,1,11,0,8,0,6,10,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345076
  decide +kernel

theorem step248262 : Forces 13 101 12 [3,1,0,11,8,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step248263 : Forces 13 101 12 [3,1,0,0,8,11,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step248264 : Forces 13 101 12 [3,1,0,0,8,0,6,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162412 : Forces 13 101 11 [3,1,0,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step248260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248261⟩, step248262⟩, True.intro⟩, step248263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248265 : Forces 13 101 12 [3,1,0,0,8,0,6,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step248266 : Forces 13 101 12 [3,1,11,0,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step248267 : Forces 13 101 12 [3,1,0,11,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step248268 : Forces 13 101 12 [3,1,0,0,8,11,6,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step248269 : Forces 13 101 12 [3,1,0,0,8,0,6,11,9,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162413 : Forces 13 101 11 [3,1,0,0,8,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step248265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248266⟩, step248267⟩, True.intro⟩, step248268⟩, True.intro⟩, step248269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96995 : Forces 13 101 10 [3,1,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162409⟩, step162410⟩, True.intro⟩, step162411⟩, True.intro⟩, step162412⟩, True.intro⟩, step162413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162414 : Forces 13 101 11 [3,1,0,0,8,0,6,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step162415 : Forces 13 101 11 [3,1,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248270 : Forces 13 101 12 [3,1,0,10,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248271 : Forces 13 101 12 [3,1,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step345077 : Forces 13 101 13 [3,1,0,10,8,11,6,0,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step345078 : Forces 13 101 13 [3,1,12,10,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345079 : Forces 13 101 13 [3,1,0,10,8,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step402016 : Forces 13 101 14 [3,1,0,10,8,11,6,0,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step402017 : Forces 13 101 14 [3,1,13,10,8,11,6,0,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402018 : Forces 13 101 14 [3,1,0,10,8,11,6,13,12,9,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step345080 : Forces 13 101 13 [3,1,0,10,8,11,6,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step402016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248272 : Forces 13 101 12 [3,1,0,10,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step345077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345079⟩, step345080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345081 : Forces 13 101 13 [3,1,0,10,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345082 : Forces 13 101 13 [3,1,12,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345083 : Forces 13 101 13 [3,1,0,10,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step402019 : Forces 13 101 14 [3,1,0,10,8,0,6,11,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step402020 : Forces 13 101 14 [3,1,13,10,8,0,6,11,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402021 : Forces 13 101 14 [3,1,0,10,8,13,6,11,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step345084 : Forces 13 101 13 [3,1,0,10,8,0,6,11,12,9,5,2] [] Required := by
  refine splitGap ?_ step402019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402020⟩, True.intro⟩, True.intro⟩, step402021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248273 : Forces 13 101 12 [3,1,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step345081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345082⟩, True.intro⟩, True.intro⟩, step345083⟩, True.intro⟩, True.intro⟩, step345084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345085 : Forces 13 101 13 [3,1,0,10,8,0,6,0,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step345086 : Forces 13 101 13 [3,1,12,10,8,0,6,0,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345087 : Forces 13 101 13 [3,1,0,10,8,12,6,0,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step345088 : Forces 13 101 13 [3,1,0,10,8,0,6,12,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step248274 : Forces 13 101 12 [3,1,0,10,8,0,6,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step345085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345086⟩, True.intro⟩, True.intro⟩, step345087⟩, True.intro⟩, step345088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162416 : Forces 13 101 11 [3,1,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step248270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248271⟩, True.intro⟩, True.intro⟩, step248272⟩, True.intro⟩, step248273⟩, step248274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162417 : Forces 13 101 11 [3,1,0,0,8,10,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step162418 : Forces 13 101 11 [3,1,0,0,8,0,6,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step248275 : Forces 13 101 12 [3,1,0,0,8,0,6,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step248276 : Forces 13 101 12 [3,1,11,0,8,0,6,0,10,9,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step248277 : Forces 13 101 12 [3,1,0,11,8,0,6,0,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step248278 : Forces 13 101 12 [3,1,0,0,8,11,6,0,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step345089 : Forces 13 101 13 [3,1,0,0,8,0,6,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step345090 : Forces 13 101 13 [3,1,12,0,8,0,6,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402022 : Forces 13 101 14 [3,1,0,12,8,0,6,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step402023 : Forces 13 101 14 [3,1,13,12,8,0,6,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402024 : Forces 13 101 14 [3,1,0,12,8,13,6,11,10,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step345091 : Forces 13 101 13 [3,1,0,12,8,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step402022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402023⟩, True.intro⟩, True.intro⟩, step402024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345092 : Forces 13 101 13 [3,1,0,0,8,12,6,11,10,9,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step248279 : Forces 13 101 12 [3,1,0,0,8,0,6,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step345089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345090⟩, step345091⟩, True.intro⟩, step345092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162419 : Forces 13 101 11 [3,1,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step248275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248276⟩, step248277⟩, True.intro⟩, step248278⟩, True.intro⟩, step248279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96996 : Forces 13 101 10 [3,1,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step162414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162415⟩, step162416⟩, True.intro⟩, step162417⟩, True.intro⟩, step162418⟩, step162419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47218 : Forces 13 101 9 [3,1,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96991⟩, step96992⟩, True.intro⟩, step96993⟩, True.intro⟩, step96994⟩, step96995⟩, step96996⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
