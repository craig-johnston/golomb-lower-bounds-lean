import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step149457 : Forces 13 101 11 [1,6,0,0,4,0,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step227980 : Forces 13 101 12 [1,6,10,0,4,0,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step321320 : Forces 13 101 13 [1,6,10,11,4,0,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step321321 : Forces 13 101 13 [1,6,10,11,4,12,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step321322 : Forces 13 101 13 [1,6,10,11,4,0,8,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step321323 : Forces 13 101 13 [1,6,10,11,4,0,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step227981 : Forces 13 101 12 [1,6,10,11,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321321⟩, True.intro⟩, step321322⟩, True.intro⟩, step321323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321324 : Forces 13 101 13 [1,6,10,0,4,11,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321325 : Forces 13 101 13 [1,6,10,12,4,11,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step389150 : Forces 13 101 14 [1,6,10,0,4,11,8,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389151 : Forces 13 101 14 [1,6,10,13,4,11,8,12,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step389152 : Forces 13 101 14 [1,6,10,0,4,11,8,12,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321326 : Forces 13 101 13 [1,6,10,0,4,11,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step389150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321327 : Forces 13 101 13 [1,6,10,0,4,11,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step227982 : Forces 13 101 12 [1,6,10,0,4,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321326⟩, True.intro⟩, step321327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321328 : Forces 13 101 13 [1,6,10,0,4,0,8,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321329 : Forces 13 101 13 [1,6,10,12,4,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step321330 : Forces 13 101 13 [1,6,10,0,4,12,8,11,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step321331 : Forces 13 101 13 [1,6,10,0,4,0,8,11,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step227983 : Forces 13 101 12 [1,6,10,0,4,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step321328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321329⟩, True.intro⟩, step321330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227984 : Forces 13 101 12 [1,6,10,0,4,0,8,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149458 : Forces 13 101 11 [1,6,10,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227981⟩, True.intro⟩, step227982⟩, True.intro⟩, step227983⟩, True.intro⟩, step227984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227985 : Forces 13 101 12 [1,6,0,10,4,0,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321332 : Forces 13 101 13 [1,6,11,10,4,0,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step321333 : Forces 13 101 13 [1,6,11,10,4,12,8,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step321334 : Forces 13 101 13 [1,6,11,10,4,0,8,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step321335 : Forces 13 101 13 [1,6,11,10,4,0,8,0,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step227986 : Forces 13 101 12 [1,6,11,10,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321333⟩, True.intro⟩, step321334⟩, True.intro⟩, step321335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321336 : Forces 13 101 13 [1,6,0,10,4,11,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321337 : Forces 13 101 13 [1,6,12,10,4,11,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step389153 : Forces 13 101 14 [1,6,0,10,4,11,8,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389154 : Forces 13 101 14 [1,6,13,10,4,11,8,12,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step389155 : Forces 13 101 14 [1,6,0,10,4,11,8,12,9,13,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step321338 : Forces 13 101 13 [1,6,0,10,4,11,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step389153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321339 : Forces 13 101 13 [1,6,0,10,4,11,8,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step227987 : Forces 13 101 12 [1,6,0,10,4,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321338⟩, True.intro⟩, step321339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321340 : Forces 13 101 13 [1,6,0,10,4,0,8,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321341 : Forces 13 101 13 [1,6,12,10,4,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step321342 : Forces 13 101 13 [1,6,0,10,4,12,8,11,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step389156 : Forces 13 101 14 [1,6,0,10,4,0,8,11,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step389157 : Forces 13 101 14 [1,6,13,10,4,0,8,11,9,12,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389158 : Forces 13 101 14 [1,6,0,10,4,13,8,11,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step321343 : Forces 13 101 13 [1,6,0,10,4,0,8,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step389156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389157⟩, True.intro⟩, True.intro⟩, step389158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227988 : Forces 13 101 12 [1,6,0,10,4,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step321340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321341⟩, True.intro⟩, True.intro⟩, step321342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227989 : Forces 13 101 12 [1,6,0,10,4,0,8,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149459 : Forces 13 101 11 [1,6,0,10,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227986⟩, True.intro⟩, True.intro⟩, step227987⟩, True.intro⟩, step227988⟩, True.intro⟩, step227989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227990 : Forces 13 101 12 [1,6,0,0,4,10,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step227991 : Forces 13 101 12 [1,6,11,0,4,10,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step321344 : Forces 13 101 13 [1,6,0,11,4,10,8,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step321345 : Forces 13 101 13 [1,6,12,11,4,10,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step389159 : Forces 13 101 14 [1,6,0,11,4,10,8,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389160 : Forces 13 101 14 [1,6,13,11,4,10,8,12,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389161 : Forces 13 101 14 [1,6,0,11,4,10,8,12,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321346 : Forces 13 101 13 [1,6,0,11,4,10,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step389159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321347 : Forces 13 101 13 [1,6,0,11,4,10,8,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227992 : Forces 13 101 12 [1,6,0,11,4,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321346⟩, True.intro⟩, step321347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321348 : Forces 13 101 13 [1,6,0,0,4,10,8,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step321349 : Forces 13 101 13 [1,6,12,0,4,10,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step389162 : Forces 13 101 14 [1,6,0,12,4,10,8,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step389163 : Forces 13 101 14 [1,6,13,12,4,10,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389164 : Forces 13 101 14 [1,6,0,12,4,10,8,11,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321350 : Forces 13 101 13 [1,6,0,12,4,10,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321351 : Forces 13 101 13 [1,6,0,0,4,10,8,11,9,12,3,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step227993 : Forces 13 101 12 [1,6,0,0,4,10,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step321348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321349⟩, step321350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227994 : Forces 13 101 12 [1,6,0,0,4,10,8,0,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149460 : Forces 13 101 11 [1,6,0,0,4,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227991⟩, step227992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227993⟩, True.intro⟩, step227994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227995 : Forces 13 101 12 [1,6,0,0,4,0,8,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step227996 : Forces 13 101 12 [1,6,11,0,4,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step321352 : Forces 13 101 13 [1,6,0,11,4,0,8,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321353 : Forces 13 101 13 [1,6,12,11,4,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step321354 : Forces 13 101 13 [1,6,0,11,4,12,8,10,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step321355 : Forces 13 101 13 [1,6,0,11,4,0,8,10,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227997 : Forces 13 101 12 [1,6,0,11,4,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step321352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321353⟩, True.intro⟩, True.intro⟩, step321354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227998 : Forces 13 101 12 [1,6,0,0,4,11,8,10,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step321356 : Forces 13 101 13 [1,6,0,0,4,0,8,10,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step321357 : Forces 13 101 13 [1,6,12,0,4,0,8,10,9,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step321358 : Forces 13 101 13 [1,6,0,12,4,0,8,10,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step321359 : Forces 13 101 13 [1,6,0,0,4,12,8,10,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step227999 : Forces 13 101 12 [1,6,0,0,4,0,8,10,9,11,3,2] [] Required := by
  refine splitGap ?_ step321356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321357⟩, step321358⟩, True.intro⟩, step321359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149461 : Forces 13 101 11 [1,6,0,0,4,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step227995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227996⟩, step227997⟩, True.intro⟩, step227998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228000 : Forces 13 101 12 [1,6,0,0,4,0,8,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228001 : Forces 13 101 12 [1,6,11,0,4,0,8,0,9,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step228002 : Forces 13 101 12 [1,6,0,11,4,0,8,0,9,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step228003 : Forces 13 101 12 [1,6,0,0,4,11,8,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step228004 : Forces 13 101 12 [1,6,0,0,4,0,8,11,9,10,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149462 : Forces 13 101 11 [1,6,0,0,4,0,8,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step228000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228001⟩, step228002⟩, True.intro⟩, step228003⟩, True.intro⟩, step228004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87506 : Forces 13 101 10 [1,6,0,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149458⟩, step149459⟩, True.intro⟩, step149460⟩, True.intro⟩, step149461⟩, True.intro⟩, step149462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149463 : Forces 13 101 11 [1,6,0,0,4,0,8,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228005 : Forces 13 101 12 [1,6,10,0,4,0,8,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step228006 : Forces 13 101 12 [1,6,10,11,4,0,8,0,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x65321071e398a),(1,p 0x8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step228007 : Forces 13 101 12 [1,6,10,0,4,11,8,0,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x154c841c2908),(1,p 0x4c84202908)] ?_
  decide +kernel

theorem step389165 : Forces 13 101 14 [1,6,10,0,4,0,8,11,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step389166 : Forces 13 101 14 [1,6,10,13,4,0,8,11,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step389167 : Forces 13 101 14 [1,6,10,0,4,13,8,11,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step441939 : Forces 13 101 16 [1,6,10,0,4,0,8,11,13,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step441940 : Forces 13 101 16 [1,6,10,15,4,0,8,11,13,9,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step441941 : Forces 13 101 16 [1,6,10,0,4,15,8,11,13,9,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step425460 : Forces 13 101 15 [1,6,10,0,4,0,8,11,13,9,3,2] [] Required := by
  refine splitGap ?_ step441939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441940⟩, True.intro⟩, step441941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389168 : Forces 13 101 14 [1,6,10,0,4,0,8,11,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425460
  decide +kernel

theorem step321360 : Forces 13 101 13 [1,6,10,0,4,0,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step389165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389166⟩, True.intro⟩, step389167⟩, True.intro⟩, True.intro⟩, step389168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228008 : Forces 13 101 12 [1,6,10,0,4,0,8,11,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321360
  decide +kernel

theorem step228009 : Forces 13 101 12 [1,6,10,0,4,0,8,0,11,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step149464 : Forces 13 101 11 [1,6,10,0,4,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step228005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228006⟩, True.intro⟩, step228007⟩, True.intro⟩, step228008⟩, step228009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149465 : Forces 13 101 11 [1,6,0,10,4,0,8,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149466 : Forces 13 101 11 [1,6,0,0,4,10,8,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step228010 : Forces 13 101 12 [1,6,0,0,4,0,8,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step228011 : Forces 13 101 12 [1,6,11,0,4,0,8,10,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step389169 : Forces 13 101 14 [1,6,0,11,4,0,8,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448502 : Forces 13 101 17 [1,6,13,11,4,0,8,10,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448503 : Forces 13 101 17 [1,6,13,11,4,16,8,10,0,9,3,2] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step448504 : Forces 13 101 17 [1,6,13,11,4,0,8,10,16,9,3,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step441942 : Forces 13 101 16 [1,6,13,11,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step448502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448503⟩, True.intro⟩, True.intro⟩, step448504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425461 : Forces 13 101 15 [1,6,13,11,4,0,8,10,0,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441942
  decide +kernel

theorem step389170 : Forces 13 101 14 [1,6,13,11,4,0,8,10,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425461
  decide +kernel

theorem step389171 : Forces 13 101 14 [1,6,0,11,4,13,8,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step448505 : Forces 13 101 17 [1,6,0,11,4,0,8,10,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448506 : Forces 13 101 17 [1,6,16,11,4,0,8,10,13,9,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step448507 : Forces 13 101 17 [1,6,0,11,4,16,8,10,13,9,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step441943 : Forces 13 101 16 [1,6,0,11,4,0,8,10,13,9,3,2] [] Required := by
  refine splitGap ?_ step448505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448506⟩, True.intro⟩, True.intro⟩, step448507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425462 : Forces 13 101 15 [1,6,0,11,4,0,8,10,13,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441943
  decide +kernel

theorem step389172 : Forces 13 101 14 [1,6,0,11,4,0,8,10,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425462
  decide +kernel

theorem step321361 : Forces 13 101 13 [1,6,0,11,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step389169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389170⟩, True.intro⟩, True.intro⟩, step389171⟩, True.intro⟩, True.intro⟩, step389172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228012 : Forces 13 101 12 [1,6,0,11,4,0,8,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321361
  decide +kernel

theorem step389173 : Forces 13 101 14 [1,6,0,0,4,11,8,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step389174 : Forces 13 101 14 [1,6,13,0,4,11,8,10,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step389175 : Forces 13 101 14 [1,6,0,13,4,11,8,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step389176 : Forces 13 101 14 [1,6,0,0,4,11,8,10,13,9,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step321362 : Forces 13 101 13 [1,6,0,0,4,11,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step389173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389174⟩, step389175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228013 : Forces 13 101 12 [1,6,0,0,4,11,8,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321362
  decide +kernel

theorem step389177 : Forces 13 101 14 [1,6,0,0,4,0,8,10,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step389178 : Forces 13 101 14 [1,6,13,0,4,0,8,10,11,9,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step441944 : Forces 13 101 16 [1,6,0,13,4,0,8,10,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441945 : Forces 13 101 16 [1,6,15,13,4,0,8,10,11,9,3,2] [] Required := by
  refine collision 0 4 7 12 35 ?_
  decide +kernel

theorem step441946 : Forces 13 101 16 [1,6,0,13,4,15,8,10,11,9,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step425463 : Forces 13 101 15 [1,6,0,13,4,0,8,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step441944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441945⟩, True.intro⟩, True.intro⟩, step441946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389179 : Forces 13 101 14 [1,6,0,13,4,0,8,10,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425463
  decide +kernel

theorem step389180 : Forces 13 101 14 [1,6,0,0,4,13,8,10,11,9,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step321363 : Forces 13 101 13 [1,6,0,0,4,0,8,10,11,9,3,2] [] Required := by
  refine splitGap ?_ step389177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389178⟩, step389179⟩, True.intro⟩, step389180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228014 : Forces 13 101 12 [1,6,0,0,4,0,8,10,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321363
  decide +kernel

theorem step149467 : Forces 13 101 11 [1,6,0,0,4,0,8,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step228010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228011⟩, step228012⟩, True.intro⟩, step228013⟩, True.intro⟩, True.intro⟩, step228014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228015 : Forces 13 101 12 [1,6,0,0,4,0,8,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step228016 : Forces 13 101 12 [1,6,11,0,4,0,8,0,10,9,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x990838f18c5162106),(1428,p 0x26420e3463142908),(1429,p 0x42103463142908)] ?_
  decide +kernel

theorem step389181 : Forces 13 101 14 [1,6,0,11,4,0,8,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389182 : Forces 13 101 14 [1,6,13,11,4,0,8,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step389183 : Forces 13 101 14 [1,6,0,11,4,13,8,0,10,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x842018c6)] ?_
  decide +kernel

theorem step448508 : Forces 13 101 17 [1,6,0,11,4,0,8,13,10,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448509 : Forces 13 101 17 [1,6,16,11,4,0,8,13,10,9,3,2] [] Required := by
  refine collision 1 3 8 11 22 ?_
  decide +kernel

theorem step448510 : Forces 13 101 17 [1,6,0,11,4,16,8,13,10,9,3,2] [] Required := by
  refine collision 5 7 8 12 24 ?_
  decide +kernel

theorem step441947 : Forces 13 101 16 [1,6,0,11,4,0,8,13,10,9,3,2] [] Required := by
  refine splitGap ?_ step448508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448509⟩, True.intro⟩, True.intro⟩, step448510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425464 : Forces 13 101 15 [1,6,0,11,4,0,8,13,10,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441947
  decide +kernel

theorem step389184 : Forces 13 101 14 [1,6,0,11,4,0,8,13,10,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425464
  decide +kernel

theorem step321364 : Forces 13 101 13 [1,6,0,11,4,0,8,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step389181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389182⟩, True.intro⟩, True.intro⟩, step389183⟩, True.intro⟩, step389184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228017 : Forces 13 101 12 [1,6,0,11,4,0,8,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step321364
  decide +kernel

theorem step228018 : Forces 13 101 12 [1,6,0,0,4,11,8,0,10,9,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step228019 : Forces 13 101 12 [1,6,0,0,4,0,8,11,10,9,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149468 : Forces 13 101 11 [1,6,0,0,4,0,8,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step228015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228016⟩, step228017⟩, True.intro⟩, step228018⟩, True.intro⟩, step228019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87507 : Forces 13 101 10 [1,6,0,0,4,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step149463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149464⟩, step149465⟩, True.intro⟩, step149466⟩, True.intro⟩, step149467⟩, step149468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87508 : Forces 13 101 10 [1,6,0,0,4,0,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step149469 : Forces 13 101 11 [1,6,9,0,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step149470 : Forces 13 101 11 [1,6,9,10,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step228020 : Forces 13 101 12 [1,6,9,0,4,10,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step228021 : Forces 13 101 12 [1,6,9,11,4,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step321365 : Forces 13 101 13 [1,6,9,0,4,10,11,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step321366 : Forces 13 101 13 [1,6,9,12,4,10,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step389185 : Forces 13 101 14 [1,6,9,0,4,10,11,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389186 : Forces 13 101 14 [1,6,9,13,4,10,11,8,12,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step389187 : Forces 13 101 14 [1,6,9,0,4,10,11,8,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321367 : Forces 13 101 13 [1,6,9,0,4,10,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step389185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321368 : Forces 13 101 13 [1,6,9,0,4,10,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228022 : Forces 13 101 12 [1,6,9,0,4,10,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321367⟩, step321368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321369 : Forces 13 101 13 [1,6,9,0,4,10,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321370 : Forces 13 101 13 [1,6,9,12,4,10,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step389188 : Forces 13 101 14 [1,6,9,0,4,10,12,8,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389189 : Forces 13 101 14 [1,6,9,13,4,10,12,8,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step389190 : Forces 13 101 14 [1,6,9,0,4,10,12,8,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step321371 : Forces 13 101 13 [1,6,9,0,4,10,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step389188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321372 : Forces 13 101 13 [1,6,9,0,4,10,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228023 : Forces 13 101 12 [1,6,9,0,4,10,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step321369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321370⟩, True.intro⟩, True.intro⟩, step321371⟩, True.intro⟩, True.intro⟩, step321372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228024 : Forces 13 101 12 [1,6,9,0,4,10,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149471 : Forces 13 101 11 [1,6,9,0,4,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228021⟩, True.intro⟩, True.intro⟩, step228022⟩, True.intro⟩, step228023⟩, step228024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228025 : Forces 13 101 12 [1,6,9,0,4,0,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step228026 : Forces 13 101 12 [1,6,9,11,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step228027 : Forces 13 101 12 [1,6,9,0,4,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321373 : Forces 13 101 13 [1,6,9,0,4,0,10,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321374 : Forces 13 101 13 [1,6,9,12,4,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step321375 : Forces 13 101 13 [1,6,9,0,4,12,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step321376 : Forces 13 101 13 [1,6,9,0,4,0,10,8,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228028 : Forces 13 101 12 [1,6,9,0,4,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step321373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321374⟩, True.intro⟩, step321375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228029 : Forces 13 101 12 [1,6,9,0,4,0,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149472 : Forces 13 101 11 [1,6,9,0,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228026⟩, True.intro⟩, step228027⟩, True.intro⟩, True.intro⟩, step228028⟩, step228029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228030 : Forces 13 101 12 [1,6,9,0,4,0,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228031 : Forces 13 101 12 [1,6,9,11,4,0,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step228032 : Forces 13 101 12 [1,6,9,0,4,11,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step321377 : Forces 13 101 13 [1,6,9,0,4,0,11,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321378 : Forces 13 101 13 [1,6,9,12,4,0,11,8,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step321379 : Forces 13 101 13 [1,6,9,0,4,12,11,8,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step321380 : Forces 13 101 13 [1,6,9,0,4,0,11,8,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step228033 : Forces 13 101 12 [1,6,9,0,4,0,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321378⟩, True.intro⟩, step321379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228034 : Forces 13 101 12 [1,6,9,0,4,0,0,8,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step149473 : Forces 13 101 11 [1,6,9,0,4,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step228030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228031⟩, True.intro⟩, step228032⟩, step228033⟩, True.intro⟩, True.intro⟩, step228034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149474 : Forces 13 101 11 [1,6,9,0,4,0,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step87509 : Forces 13 101 10 [1,6,9,0,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step149469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149470⟩, True.intro⟩, step149471⟩, step149472⟩, True.intro⟩, step149473⟩, step149474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149475 : Forces 13 101 11 [1,6,0,9,4,0,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step149476 : Forces 13 101 11 [1,6,10,9,4,0,0,8,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step228035 : Forces 13 101 12 [1,6,0,9,4,10,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step228036 : Forces 13 101 12 [1,6,11,9,4,10,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step321381 : Forces 13 101 13 [1,6,0,9,4,10,11,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321382 : Forces 13 101 13 [1,6,12,9,4,10,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step441948 : Forces 13 101 16 [1,6,0,9,4,10,11,8,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441949 : Forces 13 101 16 [1,6,15,9,4,10,11,8,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step441950 : Forces 13 101 16 [1,6,0,9,4,10,11,8,12,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step425465 : Forces 13 101 15 [1,6,0,9,4,10,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step441948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389191 : Forces 13 101 14 [1,6,0,9,4,10,11,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425465
  decide +kernel

theorem step321383 : Forces 13 101 13 [1,6,0,9,4,10,11,8,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389191
  decide +kernel

theorem step448511 : Forces 13 101 17 [1,6,0,9,4,10,11,8,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448512 : Forces 13 101 17 [1,6,16,9,4,10,11,8,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step448513 : Forces 13 101 17 [1,6,0,9,4,10,11,8,16,12,3,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step441951 : Forces 13 101 16 [1,6,0,9,4,10,11,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step448511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425466 : Forces 13 101 15 [1,6,0,9,4,10,11,8,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441951
  decide +kernel

theorem step389192 : Forces 13 101 14 [1,6,0,9,4,10,11,8,0,12,3,2] [] Required := by
  refine advance 4 6 ?_ step425466
  decide +kernel

theorem step321384 : Forces 13 101 13 [1,6,0,9,4,10,11,8,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389192
  decide +kernel

theorem step228037 : Forces 13 101 12 [1,6,0,9,4,10,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321383⟩, step321384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321385 : Forces 13 101 13 [1,6,0,9,4,10,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321386 : Forces 13 101 13 [1,6,12,9,4,10,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step441952 : Forces 13 101 16 [1,6,0,9,4,10,12,8,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step441953 : Forces 13 101 16 [1,6,15,9,4,10,12,8,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step441954 : Forces 13 101 16 [1,6,0,9,4,10,12,8,11,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step425467 : Forces 13 101 15 [1,6,0,9,4,10,12,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step441952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389193 : Forces 13 101 14 [1,6,0,9,4,10,12,8,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425467
  decide +kernel

theorem step321387 : Forces 13 101 13 [1,6,0,9,4,10,12,8,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389193
  decide +kernel

theorem step321388 : Forces 13 101 13 [1,6,0,9,4,10,0,8,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step228038 : Forces 13 101 12 [1,6,0,9,4,10,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step321385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321387⟩, True.intro⟩, True.intro⟩, step321388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228039 : Forces 13 101 12 [1,6,0,9,4,10,0,8,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149477 : Forces 13 101 11 [1,6,0,9,4,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228037⟩, True.intro⟩, step228038⟩, step228039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228040 : Forces 13 101 12 [1,6,0,9,4,0,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step228041 : Forces 13 101 12 [1,6,11,9,4,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step321389 : Forces 13 101 13 [1,6,0,9,4,11,10,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step321390 : Forces 13 101 13 [1,6,12,9,4,11,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step425468 : Forces 13 101 15 [1,6,0,9,4,11,10,8,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425469 : Forces 13 101 15 [1,6,14,9,4,11,10,8,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425470 : Forces 13 101 15 [1,6,0,9,4,11,10,8,12,14,3,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step389194 : Forces 13 101 14 [1,6,0,9,4,11,10,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step425468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321391 : Forces 13 101 13 [1,6,0,9,4,11,10,8,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389194
  decide +kernel

theorem step321392 : Forces 13 101 13 [1,6,0,9,4,11,10,8,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228042 : Forces 13 101 12 [1,6,0,9,4,11,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step321389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321391⟩, step321392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321393 : Forces 13 101 13 [1,6,0,9,4,0,10,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321394 : Forces 13 101 13 [1,6,12,9,4,0,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step425471 : Forces 13 101 15 [1,6,0,9,4,12,10,8,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425472 : Forces 13 101 15 [1,6,14,9,4,12,10,8,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step425473 : Forces 13 101 15 [1,6,0,9,4,12,10,8,11,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389195 : Forces 13 101 14 [1,6,0,9,4,12,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step425471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321395 : Forces 13 101 13 [1,6,0,9,4,12,10,8,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389195
  decide +kernel

theorem step425474 : Forces 13 101 15 [1,6,0,9,4,0,10,8,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425475 : Forces 13 101 15 [1,6,14,9,4,0,10,8,11,12,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step425476 : Forces 13 101 15 [1,6,0,9,4,14,10,8,11,12,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step389196 : Forces 13 101 14 [1,6,0,9,4,0,10,8,11,12,3,2] [] Required := by
  refine splitGap ?_ step425474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425475⟩, True.intro⟩, True.intro⟩, step425476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321396 : Forces 13 101 13 [1,6,0,9,4,0,10,8,11,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389196
  decide +kernel

theorem step228043 : Forces 13 101 12 [1,6,0,9,4,0,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step321393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321394⟩, True.intro⟩, True.intro⟩, step321395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321397 : Forces 13 101 13 [1,6,0,9,4,0,10,8,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step321398 : Forces 13 101 13 [1,6,12,9,4,0,10,8,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step321399 : Forces 13 101 13 [1,6,0,9,4,12,10,8,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step441955 : Forces 13 101 16 [1,6,0,9,4,0,10,8,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441956 : Forces 13 101 16 [1,6,15,9,4,0,10,8,12,11,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441957 : Forces 13 101 16 [1,6,0,9,4,15,10,8,12,11,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step425477 : Forces 13 101 15 [1,6,0,9,4,0,10,8,12,11,3,2] [] Required := by
  refine splitGap ?_ step441955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441956⟩, True.intro⟩, True.intro⟩, step441957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389197 : Forces 13 101 14 [1,6,0,9,4,0,10,8,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425477
  decide +kernel

theorem step321400 : Forces 13 101 13 [1,6,0,9,4,0,10,8,12,11,3,2] [] Required := by
  refine advance 3 5 ?_ step389197
  decide +kernel

theorem step228044 : Forces 13 101 12 [1,6,0,9,4,0,10,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step321397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321398⟩, True.intro⟩, True.intro⟩, step321399⟩, True.intro⟩, True.intro⟩, step321400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149478 : Forces 13 101 11 [1,6,0,9,4,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step228040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228041⟩, True.intro⟩, True.intro⟩, step228042⟩, True.intro⟩, True.intro⟩, step228043⟩, step228044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228045 : Forces 13 101 12 [1,6,0,9,4,0,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step228046 : Forces 13 101 12 [1,6,11,9,4,0,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step321401 : Forces 13 101 13 [1,6,0,9,4,11,0,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step321402 : Forces 13 101 13 [1,6,12,9,4,11,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425478 : Forces 13 101 15 [1,6,0,9,4,11,12,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425479 : Forces 13 101 15 [1,6,14,9,4,11,12,8,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step425480 : Forces 13 101 15 [1,6,0,9,4,11,12,8,10,14,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step389198 : Forces 13 101 14 [1,6,0,9,4,11,12,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step425478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321403 : Forces 13 101 13 [1,6,0,9,4,11,12,8,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389198
  decide +kernel

theorem step321404 : Forces 13 101 13 [1,6,0,9,4,11,0,8,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228047 : Forces 13 101 12 [1,6,0,9,4,11,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321403⟩, True.intro⟩, True.intro⟩, step321404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321405 : Forces 13 101 13 [1,6,0,9,4,0,11,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step321406 : Forces 13 101 13 [1,6,12,9,4,0,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425481 : Forces 13 101 15 [1,6,0,9,4,12,11,8,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425482 : Forces 13 101 15 [1,6,14,9,4,12,11,8,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step425483 : Forces 13 101 15 [1,6,0,9,4,12,11,8,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389199 : Forces 13 101 14 [1,6,0,9,4,12,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step425481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321407 : Forces 13 101 13 [1,6,0,9,4,12,11,8,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389199
  decide +kernel

theorem step425484 : Forces 13 101 15 [1,6,0,9,4,0,11,8,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425485 : Forces 13 101 15 [1,6,14,9,4,0,11,8,10,12,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step425486 : Forces 13 101 15 [1,6,0,9,4,14,11,8,10,12,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step389200 : Forces 13 101 14 [1,6,0,9,4,0,11,8,10,12,3,2] [] Required := by
  refine splitGap ?_ step425484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425485⟩, True.intro⟩, True.intro⟩, step425486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321408 : Forces 13 101 13 [1,6,0,9,4,0,11,8,10,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389200
  decide +kernel

theorem step228048 : Forces 13 101 12 [1,6,0,9,4,0,11,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step321405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321406⟩, True.intro⟩, True.intro⟩, step321407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321409 : Forces 13 101 13 [1,6,0,9,4,0,0,8,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step321410 : Forces 13 101 13 [1,6,12,9,4,0,0,8,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step321411 : Forces 13 101 13 [1,6,0,9,4,12,0,8,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step441958 : Forces 13 101 16 [1,6,0,9,4,0,12,8,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441959 : Forces 13 101 16 [1,6,15,9,4,0,12,8,10,11,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step450346 : Forces 13 101 18 [1,6,0,9,4,15,12,8,10,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450347 : Forces 13 101 18 [1,6,17,9,4,15,12,8,10,11,3,2] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step448514 : Forces 13 101 17 [1,6,0,9,4,15,12,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step450346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441960 : Forces 13 101 16 [1,6,0,9,4,15,12,8,10,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448514
  decide +kernel

theorem step425487 : Forces 13 101 15 [1,6,0,9,4,0,12,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step441958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441959⟩, True.intro⟩, True.intro⟩, step441960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389201 : Forces 13 101 14 [1,6,0,9,4,0,12,8,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425487
  decide +kernel

theorem step321412 : Forces 13 101 13 [1,6,0,9,4,0,12,8,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step389201
  decide +kernel

theorem step228049 : Forces 13 101 12 [1,6,0,9,4,0,0,8,10,11,3,2] [] Required := by
  refine splitGap ?_ step321409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321410⟩, True.intro⟩, True.intro⟩, step321411⟩, step321412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149479 : Forces 13 101 11 [1,6,0,9,4,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step228045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228046⟩, True.intro⟩, True.intro⟩, step228047⟩, step228048⟩, True.intro⟩, True.intro⟩, step228049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149480 : Forces 13 101 11 [1,6,0,9,4,0,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87510 : Forces 13 101 10 [1,6,0,9,4,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step149475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149476⟩, True.intro⟩, True.intro⟩, step149477⟩, step149478⟩, True.intro⟩, step149479⟩, step149480⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
