import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8212 : Forces 14 118 9 [1,3,0,7,0,0,6,0,0,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c9a2394834518828c2),(2,p 0x366b166d554941c89e314824418820c2),(2,p 0xd9ac5954d321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8213 : Forces 14 118 9 [1,3,8,7,0,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36dae520e4d11ca40c51852882942),(62,p 0x1b358b36baa4a0e4511ca40a51852882942),(27,p 0x1b358b36baa4a0e44f18a40a51852882942),(418,p 0x366b166d754941c89e3148),(27,p 0x366b166d74c941c79e3148),(10,p 0x366b166534c841c79a3148),(99,p 0x366b165d34c841c79a2948),(275,p 0xd9ac5954d321071e314a),(89,p 0xd9ac5954d321071a314a),(10,p 0xd9ac5954d121071a294a),(179,p 0xd9ac59321081a294a)] ?_
  decide +kernel

theorem step8214 : Forces 14 118 9 [1,3,0,7,8,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(213,p 0x1b358b36dae520e4c9314418834518828c2),(213,p 0x1b358b36dae520e4c8314398834518828c2),(212,p 0x1b358b36dae520e4c831439882c518828c2),(426,p 0x1b358b36baa4a0e44831439882c518828c2),(213,p 0x358c264210)] ?_
  decide +kernel

theorem step8215 : Forces 14 118 9 [1,3,0,7,0,8,6,0,0,0,5,0,2] [] Required := by
  refine priced 9997 [(57,p 0x1b358b36db66a0e2d062649483c718838c2),(518,p 0x1b358b36baa4a0e25061e394824418820c2),(776,p 0x1b358b36ba64a0e21061e394824418820c2),(229,p 0x1b358b2eaa64a0e21061e314824418820c2),(202,p 0x358c264210),(229,p 0xc6304a52)] ?_
  decide +kernel

theorem step16884 : Forces 14 118 10 [1,3,0,7,0,0,6,8,0,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16885 : Forces 14 118 10 [1,3,9,7,0,0,6,8,0,0,5,0,2] [] Required := by
  refine priced 10001 [(376,p 0xd9ac59b6cb4a0524e4d11ca40a51852882942),(422,p 0xd9ac59b64a4a0524e4d11ca40a51852882942),(94,p 0x1b358b36b92940949c89e3148),(235,p 0x1b358b32a92940949c89e2948),(141,p 0x366b165d5252822394a),(47,p 0x366b1655325281e314a),(93,p 0xd9ac59525291e294a),(47,p 0x18c6094a4318c),(1127,p 0x6318)] ?_
  decide +kernel

theorem step16886 : Forces 14 118 10 [1,3,0,7,9,0,6,8,0,0,5,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step16887 : Forces 14 118 10 [1,3,0,7,0,9,6,8,0,0,5,0,2] [] Required := by
  refine priced 10000 [(886,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(380,p 0xd9ac59b5ca4a04a4e25261e314824418820c2),(126,p 0x6cd62cdaa525025271e314824418820c2),(127,p 0x6cd62cbaa4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step16888 : Forces 14 118 10 [1,3,0,7,0,0,6,8,9,0,5,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step16889 : Forces 14 118 10 [1,3,0,7,0,0,6,8,0,9,5,0,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step16890 : Forces 14 118 10 [1,3,0,7,0,0,6,8,0,0,5,9,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step8216 : Forces 14 118 9 [1,3,0,7,0,0,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16885⟩, True.intro⟩, step16886⟩, step16887⟩, True.intro⟩, True.intro⟩, step16888⟩, step16889⟩, True.intro⟩, step16890⟩, True.intro⟩
  decide +kernel

theorem step16891 : Forces 14 118 10 [1,3,0,7,0,0,6,0,8,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16892 : Forces 14 118 10 [1,3,9,7,0,0,6,0,8,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step16893 : Forces 14 118 10 [1,3,0,7,9,0,6,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step16894 : Forces 14 118 10 [1,3,0,7,0,9,6,0,8,0,5,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2),(1,p 0xd9ac59b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step16895 : Forces 14 118 10 [1,3,0,7,0,0,6,9,8,0,5,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step16896 : Forces 14 118 10 [1,3,0,7,0,0,6,0,8,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31038 : Forces 14 118 11 [1,3,0,7,0,0,6,0,8,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31039 : Forces 14 118 11 [1,3,10,7,0,0,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31040 : Forces 14 118 11 [1,3,0,7,10,0,6,0,8,0,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x1b35492a520e4c831439882c518828c2),(555,p 0x1b31492a4a0e4c831439882c518828c2),(556,p 0x4210)] ?_
  decide +kernel

theorem step31041 : Forces 14 118 11 [1,3,0,7,0,10,6,0,8,0,5,9,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step31042 : Forces 14 118 11 [1,3,0,7,0,0,6,10,8,0,5,9,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step31043 : Forces 14 118 11 [1,3,0,7,0,0,6,0,8,10,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step16897 : Forces 14 118 10 [1,3,0,7,0,0,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step31038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31039⟩, True.intro⟩, step31040⟩, step31041⟩, True.intro⟩, step31042⟩, True.intro⟩, step31043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8217 : Forces 14 118 9 [1,3,0,7,0,0,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step16891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16892⟩, True.intro⟩, step16893⟩, step16894⟩, True.intro⟩, step16895⟩, True.intro⟩, step16896⟩, True.intro⟩, step16897⟩, True.intro⟩
  decide +kernel

theorem step8218 : Forces 14 118 9 [1,3,0,7,0,0,6,0,0,8,5,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b358b1ac51954941c89e39482c418820c2)] ?_
  decide +kernel

theorem step16898 : Forces 14 118 10 [1,3,0,7,0,0,6,0,0,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step16899 : Forces 14 118 10 [1,3,9,7,0,0,6,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step57317 : Forces 14 118 12 [1,3,0,7,9,0,6,0,0,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57318 : Forces 14 118 12 [1,3,11,7,9,0,6,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57319 : Forces 14 118 12 [1,3,0,7,9,11,6,0,0,0,5,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c420c24418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step98271 : Forces 14 118 13 [1,3,0,7,9,0,6,11,0,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98272 : Forces 14 118 13 [1,3,12,7,9,0,6,11,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98273 : Forces 14 118 13 [1,3,0,7,9,12,6,11,0,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b5c94a04a4e2c518828c2),(3,p 0x2a4a52)] ?_
  decide +kernel

theorem step164748 : Forces 14 118 15 [1,3,0,7,9,0,6,11,12,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164749 : Forces 14 118 15 [1,3,14,7,9,0,6,11,12,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step164750 : Forces 14 118 15 [1,3,0,7,9,14,6,11,12,0,5,8,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step164751 : Forces 14 118 15 [1,3,0,7,9,0,6,11,12,14,5,8,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step139315 : Forces 14 118 14 [1,3,0,7,9,0,6,11,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step164748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164749⟩, True.intro⟩, True.intro⟩, step164750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98274 : Forces 14 118 13 [1,3,0,7,9,0,6,11,12,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139315
  decide +kernel

theorem step98275 : Forces 14 118 13 [1,3,0,7,9,0,6,11,0,12,5,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step57320 : Forces 14 118 12 [1,3,0,7,9,0,6,11,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step98271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98272⟩, True.intro⟩, True.intro⟩, step98273⟩, True.intro⟩, True.intro⟩, step98274⟩, step98275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57321 : Forces 14 118 12 [1,3,0,7,9,0,6,0,11,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step57322 : Forces 14 118 12 [1,3,0,7,9,0,6,0,0,11,5,8,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step31044 : Forces 14 118 11 [1,3,0,7,9,0,6,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step57317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57318⟩, True.intro⟩, True.intro⟩, step57319⟩, True.intro⟩, step57320⟩, step57321⟩, step57322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16900 : Forces 14 118 10 [1,3,0,7,9,0,6,0,0,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31044
  decide +kernel

theorem step16901 : Forces 14 118 10 [1,3,0,7,0,9,6,0,0,0,5,8,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step16902 : Forces 14 118 10 [1,3,0,7,0,0,6,9,0,0,5,8,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step57323 : Forces 14 118 12 [1,3,0,7,0,0,6,0,9,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57324 : Forces 14 118 12 [1,3,11,7,0,0,6,0,9,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98276 : Forces 14 118 13 [1,3,0,7,11,0,6,0,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98277 : Forces 14 118 13 [1,3,12,7,11,0,6,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98278 : Forces 14 118 13 [1,3,0,7,11,12,6,0,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step98279 : Forces 14 118 13 [1,3,0,7,11,0,6,12,9,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step98280 : Forces 14 118 13 [1,3,0,7,11,0,6,0,9,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57325 : Forces 14 118 12 [1,3,0,7,11,0,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98277⟩, True.intro⟩, True.intro⟩, step98278⟩, True.intro⟩, step98279⟩, True.intro⟩, step98280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98281 : Forces 14 118 13 [1,3,0,7,0,11,6,0,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98282 : Forces 14 118 13 [1,3,12,7,0,11,6,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98283 : Forces 14 118 13 [1,3,0,7,12,11,6,0,9,0,5,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step164752 : Forces 14 118 15 [1,3,0,7,0,11,6,12,9,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164753 : Forces 14 118 15 [1,3,14,7,0,11,6,12,9,0,5,8,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step164754 : Forces 14 118 15 [1,3,0,7,14,11,6,12,9,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step164755 : Forces 14 118 15 [1,3,0,7,0,11,6,12,9,14,5,8,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step139316 : Forces 14 118 14 [1,3,0,7,0,11,6,12,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step164752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164753⟩, True.intro⟩, step164754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98284 : Forces 14 118 13 [1,3,0,7,0,11,6,12,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139316
  decide +kernel

theorem step98285 : Forces 14 118 13 [1,3,0,7,0,11,6,0,9,12,5,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step57326 : Forces 14 118 12 [1,3,0,7,0,11,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98282⟩, True.intro⟩, step98283⟩, True.intro⟩, True.intro⟩, step98284⟩, True.intro⟩, step98285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98286 : Forces 14 118 13 [1,3,0,7,0,0,6,11,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step98287 : Forces 14 118 13 [1,3,12,7,0,0,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164756 : Forces 14 118 15 [1,3,0,7,12,0,6,11,9,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164757 : Forces 14 118 15 [1,3,14,7,12,0,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step164758 : Forces 14 118 15 [1,3,0,7,12,14,6,11,9,0,5,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step164759 : Forces 14 118 15 [1,3,0,7,12,0,6,11,9,14,5,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step139317 : Forces 14 118 14 [1,3,0,7,12,0,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step164756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164757⟩, True.intro⟩, True.intro⟩, step164758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98288 : Forces 14 118 13 [1,3,0,7,12,0,6,11,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139317
  decide +kernel

theorem step164760 : Forces 14 118 15 [1,3,0,7,0,12,6,11,9,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164761 : Forces 14 118 15 [1,3,14,7,0,12,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step164762 : Forces 14 118 15 [1,3,0,7,14,12,6,11,9,0,5,8,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step164763 : Forces 14 118 15 [1,3,0,7,0,12,6,11,9,14,5,8,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step139318 : Forces 14 118 14 [1,3,0,7,0,12,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step164760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164761⟩, True.intro⟩, step164762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98289 : Forces 14 118 13 [1,3,0,7,0,12,6,11,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139318
  decide +kernel

theorem step98290 : Forces 14 118 13 [1,3,0,7,0,0,6,11,9,12,5,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step57327 : Forces 14 118 12 [1,3,0,7,0,0,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98287⟩, True.intro⟩, step98288⟩, step98289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57328 : Forces 14 118 12 [1,3,0,7,0,0,6,0,9,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31045 : Forces 14 118 11 [1,3,0,7,0,0,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step57323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57324⟩, True.intro⟩, step57325⟩, step57326⟩, True.intro⟩, step57327⟩, True.intro⟩, step57328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16903 : Forces 14 118 10 [1,3,0,7,0,0,6,0,9,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31045
  decide +kernel

theorem step16904 : Forces 14 118 10 [1,3,0,7,0,0,6,0,0,9,5,8,2] [] Required := by
  refine priced 10003 [(556,p 0x1b54941c89e314824418820c2),(1111,p 0x1754841c89e314824418820c2),(1111,p 0x8420294a)] ?_
  decide +kernel

theorem step8219 : Forces 14 118 9 [1,3,0,7,0,0,6,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step16898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16899⟩, True.intro⟩, step16900⟩, step16901⟩, True.intro⟩, step16902⟩, step16903⟩, step16904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3437 : Forces 14 118 8 [1,3,0,7,0,0,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step8212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8213⟩, True.intro⟩, step8214⟩, step8215⟩, True.intro⟩, step8216⟩, step8217⟩, step8218⟩, True.intro⟩, step8219⟩, True.intro⟩
  decide +kernel

theorem step8220 : Forces 14 118 9 [1,3,0,0,7,0,6,0,0,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c990628f34518828c2),(2,p 0x366b166d554941c88e628d24418820c2),(2,p 0x366b165534c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8221 : Forces 14 118 9 [1,3,8,0,7,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 9998 [(312,p 0x1b358b36dae520e4c831478c41852082902),(625,p 0x1b358b36ba64a0e44731458a41842082102),(469,p 0x1b358b2eba64a0e44731458841842082102),(469,p 0x1b358b2e9a6420e3c63142108)] ?_
  decide +kernel

theorem step8222 : Forces 14 118 9 [1,3,0,8,7,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(213,p 0x1b358b36dae520e4c9314418834518828c2),(213,p 0x1b358b36dae520e4c8314398834518828c2),(212,p 0x1b358b36dae520e4c831439882c518828c2),(426,p 0x1b358b36baa4a0e44831439882c518828c2),(213,p 0x358c264210)] ?_
  decide +kernel

theorem step8223 : Forces 14 118 9 [1,3,0,0,7,8,6,0,0,0,5,0,2] [] Required := by
  refine priced 4999 [(225,p 0x1b358b36dae520e25061282913c618830c2),(16,p 0x1b358b36daa4a0e210610828f34618830c2),(161,p 0xd9ac59b5d3250710830d1c318818c2),(16,p 0x6cd62cdaa990838b1c318818c2),(434,p 0x6cd62cbaa990838b1c318818c2),(16,p 0x6cd62cba6890838b1c318818c2)] ?_
  decide +kernel

theorem step16905 : Forces 14 118 10 [1,3,0,0,7,0,6,8,0,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16906 : Forces 14 118 10 [1,3,9,0,7,0,6,8,0,0,5,0,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ac59b6cb4a05a4e4c931478c41852082902),(790,p 0xd9ac59b5ca4a04a4e44831458a41852082902),(526,p 0x6cd62cba64a503c63142108),(263,p 0x6cd62caa64a503c63142108)] ?_
  decide +kernel

theorem step16907 : Forces 14 118 10 [1,3,0,9,7,0,6,8,0,0,5,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step16908 : Forces 14 118 10 [1,3,0,0,7,9,6,8,0,0,5,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cdb65a50252712930f2c518828c2),(85,p 0x6cd62cdae5a50252712930d2c418820c2),(169,p 0x6cd62cdae5250252712930d24418820c2),(170,p 0x366b166d7252812938d24418820c2),(169,p 0x1b358b2e992940b24318818c2),(424,p 0x1b358b2e992940b1c318818c2),(85,p 0xd9ac59325281218c6)] ?_
  decide +kernel

theorem step16909 : Forces 14 118 10 [1,3,0,0,7,0,6,8,9,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step16910 : Forces 14 118 10 [1,3,0,0,7,0,6,8,0,9,5,0,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step16911 : Forces 14 118 10 [1,3,0,0,7,0,6,8,0,0,5,9,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step8224 : Forces 14 118 9 [1,3,0,0,7,0,6,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16906⟩, step16907⟩, True.intro⟩, step16908⟩, True.intro⟩, True.intro⟩, step16909⟩, step16910⟩, True.intro⟩, step16911⟩, True.intro⟩
  decide +kernel

theorem step16912 : Forces 14 118 10 [1,3,0,0,7,0,6,0,8,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31046 : Forces 14 118 11 [1,3,9,0,7,0,6,0,8,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31047 : Forces 14 118 11 [1,3,9,10,7,0,6,0,8,0,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31048 : Forces 14 118 11 [1,3,9,0,7,10,6,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x6cd62cd9aa497290712830941478e41862083102),(968,p 0x1b358b2e52924c841c2108),(484,p 0x6b18)] ?_
  decide +kernel

theorem step31049 : Forces 14 118 11 [1,3,9,0,7,0,6,10,8,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x6cd62cd9aa48b520528e4c931478c41852082902),(3,p 0x6cd62cb94a48f18c5162106)] ?_
  decide +kernel

theorem step31050 : Forces 14 118 11 [1,3,9,0,7,0,6,0,8,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31051 : Forces 14 118 11 [1,3,9,0,7,0,6,0,8,0,5,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step16913 : Forces 14 118 10 [1,3,9,0,7,0,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step31046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31047⟩, True.intro⟩, step31048⟩, True.intro⟩, step31049⟩, True.intro⟩, step31050⟩, True.intro⟩, step31051⟩, True.intro⟩
  decide +kernel

theorem step16914 : Forces 14 118 10 [1,3,0,9,7,0,6,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step16915 : Forces 14 118 10 [1,3,0,0,7,9,6,0,8,0,5,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16916 : Forces 14 118 10 [1,3,0,0,7,0,6,9,8,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step16917 : Forces 14 118 10 [1,3,0,0,7,0,6,0,8,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31052 : Forces 14 118 11 [1,3,0,0,7,0,6,0,8,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31053 : Forces 14 118 11 [1,3,10,0,7,0,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31054 : Forces 14 118 11 [1,3,0,10,7,0,6,0,8,0,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x1b35492a520e4c831439882c518828c2),(555,p 0x1b31492a4a0e4c831439882c518828c2),(556,p 0x4210)] ?_
  decide +kernel

theorem step31055 : Forces 14 118 11 [1,3,0,0,7,10,6,0,8,0,5,9,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step31056 : Forces 14 118 11 [1,3,0,0,7,0,6,10,8,0,5,9,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step31057 : Forces 14 118 11 [1,3,0,0,7,0,6,0,8,10,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16918 : Forces 14 118 10 [1,3,0,0,7,0,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step31052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31053⟩, step31054⟩, True.intro⟩, step31055⟩, True.intro⟩, step31056⟩, True.intro⟩, step31057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8225 : Forces 14 118 9 [1,3,0,0,7,0,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step16912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16913⟩, step16914⟩, True.intro⟩, step16915⟩, True.intro⟩, step16916⟩, True.intro⟩, step16917⟩, True.intro⟩, step16918⟩, True.intro⟩
  decide +kernel

theorem step8226 : Forces 14 118 9 [1,3,0,0,7,0,6,0,0,8,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x1b358b1ac51b5ca41c990628f34518828c2),(510,p 0x1b358b1ac51b5ca41c890628f2c518828c2),(306,p 0x1b358b1ac51754941c890628b2c418820c2),(409,p 0x1b358b1ac51544841c88e628b1c318818c2)] ?_
  decide +kernel

theorem step16919 : Forces 14 118 10 [1,3,0,0,7,0,6,0,0,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16920 : Forces 14 118 10 [1,3,9,0,7,0,6,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step57329 : Forces 14 118 12 [1,3,0,9,7,0,6,0,0,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57330 : Forces 14 118 12 [1,3,11,9,7,0,6,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57331 : Forces 14 118 12 [1,3,0,9,7,11,6,0,0,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0xdae9928388418420a2c518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step98291 : Forces 14 118 13 [1,3,0,9,7,0,6,11,0,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98292 : Forces 14 118 13 [1,3,12,9,7,0,6,11,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98293 : Forces 14 118 13 [1,3,0,9,7,12,6,11,0,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b5c94a04a4e2c518828c2),(3,p 0x2a4a52)] ?_
  decide +kernel

theorem step164764 : Forces 14 118 15 [1,3,0,9,7,0,6,11,12,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164765 : Forces 14 118 15 [1,3,14,9,7,0,6,11,12,0,5,8,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step164766 : Forces 14 118 15 [1,3,0,9,7,14,6,11,12,0,5,8,2] [] Required := by
  refine priced 9999 [(370,p 0xd9aa48b520528e2c518828c2),(741,p 0x6cc52452902c518828c2)] ?_
  decide +kernel

theorem step164767 : Forces 14 118 15 [1,3,0,9,7,0,6,11,12,14,5,8,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step139319 : Forces 14 118 14 [1,3,0,9,7,0,6,11,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step164764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164765⟩, True.intro⟩, True.intro⟩, step164766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98294 : Forces 14 118 13 [1,3,0,9,7,0,6,11,12,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139319
  decide +kernel

theorem step98295 : Forces 14 118 13 [1,3,0,9,7,0,6,11,0,12,5,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step57332 : Forces 14 118 12 [1,3,0,9,7,0,6,11,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step98291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98292⟩, True.intro⟩, True.intro⟩, step98293⟩, True.intro⟩, True.intro⟩, step98294⟩, step98295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57333 : Forces 14 118 12 [1,3,0,9,7,0,6,0,11,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step57334 : Forces 14 118 12 [1,3,0,9,7,0,6,0,0,11,5,8,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step31058 : Forces 14 118 11 [1,3,0,9,7,0,6,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step57329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57330⟩, True.intro⟩, True.intro⟩, step57331⟩, True.intro⟩, step57332⟩, step57333⟩, step57334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16921 : Forces 14 118 10 [1,3,0,9,7,0,6,0,0,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31058
  decide +kernel

theorem step16922 : Forces 14 118 10 [1,3,0,0,7,9,6,0,0,0,5,8,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step16923 : Forces 14 118 10 [1,3,0,0,7,0,6,9,0,0,5,8,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step57335 : Forces 14 118 12 [1,3,0,0,7,0,6,0,9,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57336 : Forces 14 118 12 [1,3,11,0,7,0,6,0,9,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98296 : Forces 14 118 13 [1,3,0,11,7,0,6,0,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98297 : Forces 14 118 13 [1,3,12,11,7,0,6,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98298 : Forces 14 118 13 [1,3,0,11,7,12,6,0,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step98299 : Forces 14 118 13 [1,3,0,11,7,0,6,12,9,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step98300 : Forces 14 118 13 [1,3,0,11,7,0,6,0,9,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57337 : Forces 14 118 12 [1,3,0,11,7,0,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98297⟩, True.intro⟩, True.intro⟩, step98298⟩, True.intro⟩, step98299⟩, True.intro⟩, step98300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98301 : Forces 14 118 13 [1,3,0,0,7,11,6,0,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98302 : Forces 14 118 13 [1,3,12,0,7,11,6,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164768 : Forces 14 118 15 [1,3,0,12,7,11,6,0,9,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164769 : Forces 14 118 15 [1,3,14,12,7,11,6,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step181839 : Forces 14 118 17 [1,3,0,12,7,11,6,14,9,0,5,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181840 : Forces 14 118 17 [1,3,16,12,7,11,6,14,9,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step181841 : Forces 14 118 17 [1,3,0,12,7,11,6,14,9,16,5,8,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step175419 : Forces 14 118 16 [1,3,0,12,7,11,6,14,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step181839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164770 : Forces 14 118 15 [1,3,0,12,7,11,6,14,9,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175419
  decide +kernel

theorem step164771 : Forces 14 118 15 [1,3,0,12,7,11,6,0,9,14,5,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step139320 : Forces 14 118 14 [1,3,0,12,7,11,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step164768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164770⟩, True.intro⟩, step164771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98303 : Forces 14 118 13 [1,3,0,12,7,11,6,0,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139320
  decide +kernel

theorem step98304 : Forces 14 118 13 [1,3,0,0,7,11,6,12,9,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step98305 : Forces 14 118 13 [1,3,0,0,7,11,6,0,9,12,5,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step57338 : Forces 14 118 12 [1,3,0,0,7,11,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98302⟩, step98303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98304⟩, True.intro⟩, step98305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98306 : Forces 14 118 13 [1,3,0,0,7,0,6,11,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98307 : Forces 14 118 13 [1,3,12,0,7,0,6,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164772 : Forces 14 118 15 [1,3,0,12,7,0,6,11,9,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164773 : Forces 14 118 15 [1,3,14,12,7,0,6,11,9,0,5,8,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step164774 : Forces 14 118 15 [1,3,0,12,7,14,6,11,9,0,5,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step164775 : Forces 14 118 15 [1,3,0,12,7,0,6,11,9,14,5,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step139321 : Forces 14 118 14 [1,3,0,12,7,0,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step164772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164773⟩, True.intro⟩, True.intro⟩, step164774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98308 : Forces 14 118 13 [1,3,0,12,7,0,6,11,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139321
  decide +kernel

theorem step98309 : Forces 14 118 13 [1,3,0,0,7,12,6,11,9,0,5,8,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step98310 : Forces 14 118 13 [1,3,0,0,7,0,6,11,9,12,5,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step57339 : Forces 14 118 12 [1,3,0,0,7,0,6,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98307⟩, step98308⟩, True.intro⟩, step98309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57340 : Forces 14 118 12 [1,3,0,0,7,0,6,0,9,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31059 : Forces 14 118 11 [1,3,0,0,7,0,6,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step57335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57336⟩, step57337⟩, True.intro⟩, step57338⟩, True.intro⟩, step57339⟩, True.intro⟩, step57340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16924 : Forces 14 118 10 [1,3,0,0,7,0,6,0,9,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31059
  decide +kernel

theorem step16925 : Forces 14 118 10 [1,3,0,0,7,0,6,0,0,9,5,8,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5ca41c890628f2c518828c2),(834,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step8227 : Forces 14 118 9 [1,3,0,0,7,0,6,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step16919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16920⟩, step16921⟩, True.intro⟩, step16922⟩, True.intro⟩, step16923⟩, step16924⟩, step16925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3438 : Forces 14 118 8 [1,3,0,0,7,0,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step8220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8221⟩, step8222⟩, True.intro⟩, step8223⟩, True.intro⟩, step8224⟩, step8225⟩, step8226⟩, True.intro⟩, step8227⟩, True.intro⟩
  decide +kernel

theorem step8228 : Forces 14 118 9 [1,3,0,0,0,7,6,0,0,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c4a0c44f34518828c2),(2,p 0x366b166d554941c420c3cd24418820c2),(2,p 0x1b358b2a9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8229 : Forces 14 118 9 [1,3,8,0,0,7,6,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(270,p 0x1b358b36dae5a0e2d062688e41872083902),(676,p 0x1b358b36ba64a0e21061e58841842082102),(203,p 0x1b358b2eaa64a0e21061e58841842082102),(67,p 0xd9ac59755321071e58841842082102),(676,p 0xd9ac5974d121071a2108)] ?_
  decide +kernel

theorem step8230 : Forces 14 118 9 [1,3,0,8,0,7,6,0,0,0,5,0,2] [] Required := by
  refine priced 9997 [(57,p 0x1b358b36db66a0e2d062649483c718838c2),(518,p 0x1b358b36baa4a0e25061e394824418820c2),(776,p 0x1b358b36ba64a0e21061e394824418820c2),(229,p 0x1b358b2eaa64a0e21061e314824418820c2),(202,p 0x358c264210),(229,p 0xc6304a52)] ?_
  decide +kernel

theorem step8231 : Forces 14 118 9 [1,3,0,0,8,7,6,0,0,0,5,0,2] [] Required := by
  refine priced 4999 [(225,p 0x1b358b36dae520e25061282913c618830c2),(16,p 0x1b358b36daa4a0e210610828f34618830c2),(161,p 0xd9ac59b5d3250710830d1c318818c2),(16,p 0x6cd62cdaa990838b1c318818c2),(434,p 0x6cd62cbaa990838b1c318818c2),(16,p 0x6cd62cba6890838b1c318818c2)] ?_
  decide +kernel

theorem step8232 : Forces 14 118 9 [1,3,0,0,0,7,6,8,0,0,5,0,2] [] Required := by
  refine priced 10003 [(469,p 0x1b358b36b94940949c4a4c44f24418820c2),(469,p 0x1b358b36b94940949c4a4c44d24418820c2),(156,p 0x1b358b36a94940949c4a4c44d24418820c2),(312,p 0x1b358b36a92940949c4a4c44d24418820c2),(157,p 0xd9ac59b5494a04a4e3cd24418820c2),(156,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step16926 : Forces 14 118 10 [1,3,0,0,0,7,6,0,8,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16927 : Forces 14 118 10 [1,3,9,0,0,7,6,0,8,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step16928 : Forces 14 118 10 [1,3,0,9,0,7,6,0,8,0,5,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2),(1,p 0xd9ac59b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step16929 : Forces 14 118 10 [1,3,0,0,9,7,6,0,8,0,5,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16930 : Forces 14 118 10 [1,3,0,0,0,7,6,9,8,0,5,0,2] [] Required := by
  refine priced 10003 [(308,p 0xd9ac59b35491aa40b51c5a8c4d33c618830c2),(769,p 0x366b166ca52452903cd24418820c2),(461,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step16931 : Forces 14 118 10 [1,3,0,0,0,7,6,0,8,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c4a0c44f34518828c2),(2,p 0x6cd62c6b1454941c420c3cd24418820c2),(2,p 0x1b358b26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31060 : Forces 14 118 11 [1,3,0,0,0,7,6,0,8,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step31061 : Forces 14 118 11 [1,3,10,0,0,7,6,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31062 : Forces 14 118 11 [1,3,0,10,0,7,6,0,8,0,5,9,2] [] Required := by
  refine priced 10002 [(833,p 0x1b2d49264a0e250622394824418820c2),(834,p 0x1b2d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step31063 : Forces 14 118 11 [1,3,0,0,10,7,6,0,8,0,5,9,2] [] Required := by
  refine priced 9 [(1,p 0xd96a493250712830f24418820c2),(1,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step31064 : Forces 14 118 11 [1,3,0,0,0,7,6,10,8,0,5,9,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step31065 : Forces 14 118 11 [1,3,0,0,0,7,6,0,8,10,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step16932 : Forces 14 118 10 [1,3,0,0,0,7,6,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step31060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31061⟩, step31062⟩, step31063⟩, True.intro⟩, True.intro⟩, step31064⟩, True.intro⟩, step31065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8233 : Forces 14 118 9 [1,3,0,0,0,7,6,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step16926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16927⟩, step16928⟩, step16929⟩, True.intro⟩, True.intro⟩, step16930⟩, True.intro⟩, step16931⟩, True.intro⟩, step16932⟩, True.intro⟩
  decide +kernel

theorem step8234 : Forces 14 118 9 [1,3,0,0,0,7,6,0,0,8,5,0,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step8235 : Forces 14 118 9 [1,3,0,0,0,7,6,0,0,0,5,8,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step3439 : Forces 14 118 8 [1,3,0,0,0,7,6,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step8228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8229⟩, step8230⟩, step8231⟩, True.intro⟩, True.intro⟩, step8232⟩, step8233⟩, step8234⟩, True.intro⟩, step8235⟩, True.intro⟩
  decide +kernel

end Pure14L118
