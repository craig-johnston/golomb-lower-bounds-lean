import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step52514 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931282e51cc4cf34618830c2),(4,p 0x10c283166d92d282e51cc44f34618830c2),(12,p 0x10c273166d92d282a49cc44f34518828c2),(8,p 0x10b6631665729282641cc3cb24418820c2),(4,p 0x36c98c59729292239cc3491c318818c2),(2,p 0x3663185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step52515 : Forces 17 181 13 [1,3,12,0,0,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step87834 : Forces 17 181 15 [1,3,0,12,0,8,0,10,0,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98941728e626394834618830c2),(4,p 0x861418b36c96941728e622394834618830c2),(12,p 0x861398b36c96941524e622394834518828c2),(8,p 0x85b318b32b94941320e61e294824418820c2),(4,p 0x6d9318b2e5252447398314a1c318818c2),(2,p 0x6cc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step87835 : Forces 17 181 15 [1,3,14,12,0,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a92948739c294a)] ?_
  decide +kernel

theorem step87836 : Forces 17 181 15 [1,3,0,12,14,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(185,p 0x430a0c59b64c4a0b94730939441c834618830c2),(371,p 0x430a0c59b64b4a0b94730839439c834618830c2),(185,p 0x4309cc59964b4a0a92730839439c834618830c2),(185,p 0x216cc62ccae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step108331 : Forces 17 181 16 [1,3,0,12,0,8,14,10,0,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step108332 : Forces 17 181 16 [1,3,15,12,0,8,14,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a4294a)] ?_
  decide +kernel

theorem step108333 : Forces 17 181 16 [1,3,0,12,15,8,14,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10007 [(50,p 0x10c2831685b312816938b4984a4a3c718838c2),(214,p 0x10c283166d9312816938a4984a4a3c618830c2),(66,p 0x10c283166d9312816938a4984a4a34618830c2),(124,p 0x861418b36c96940b49c4a4c34618830c2),(157,p 0x861418b36c96940b49c4a4c34518828c2),(33,p 0x42d9ac5995cb4a04a4e2c518828c2),(297,p 0x42d98c5995ca4a04a4e24418820c2),(181,p 0x1b318c2e4a521c318818c2)] ?_
  decide +kernel

theorem step108334 : Forces 17 181 16 [1,3,0,12,0,8,14,10,15,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(351,p 0x2185062ce98a48c5205a8e294626414834618830c2),(88,p 0x2185062cd98a48c5205a8e294626414834618830c2),(526,p 0x85b318b325a9229481e314824418820c2),(263,p 0x42d98c59729491a294824418820c2)] ?_
  decide +kernel

theorem step108335 : Forces 17 181 16 [1,3,0,12,0,8,14,10,0,15,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step108336 : Forces 17 181 16 [1,3,0,12,0,8,14,10,0,0,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step108337 : Forces 17 181 16 [1,3,0,12,0,8,14,10,0,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59b64b4a0524e25262239482c518828c2),(785,p 0x6cc62cbaa4a5025271e314824418820c2),(196,p 0x94a4294a)] ?_
  decide +kernel

theorem step87837 : Forces 17 181 15 [1,3,0,12,0,8,14,10,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108332⟩, True.intro⟩, step108333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108334⟩, step108335⟩, True.intro⟩, step108336⟩, step108337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108338 : Forces 17 181 16 [1,3,0,12,0,8,0,10,14,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step108339 : Forces 17 181 16 [1,3,15,12,0,8,0,10,14,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step108340 : Forces 17 181 16 [1,3,0,12,15,8,0,10,14,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062cd98a48c520b94730939439c834618830c2),(208,p 0x2185062cc98a48b520a92730839439c834618830c2),(417,p 0x10b6631664b52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step108341 : Forces 17 181 16 [1,3,0,12,0,8,15,10,14,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x2185062cd98a48c5205a8e294626414834618830c2),(641,p 0x85d318b325a9229481e314824418820c2),(128,p 0x85b318b325a9229481e314824418820c2),(128,p 0x42c98c59729491a294824418820c2)] ?_
  decide +kernel

theorem step108342 : Forces 17 181 16 [1,3,0,12,0,8,0,10,14,15,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step108343 : Forces 17 181 16 [1,3,0,12,0,8,0,10,14,0,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step108344 : Forces 17 181 16 [1,3,0,12,0,8,0,10,14,0,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(152,p 0x10a0c59d314916a41728e626414834618830c2),(303,p 0x10a0c599314916a41524e622394834618830c2),(303,p 0x109ac5992d4916a41324e61e314824418820c2),(454,p 0xe98c5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step87838 : Forces 17 181 15 [1,3,0,12,0,8,0,10,14,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108339⟩, True.intro⟩, step108340⟩, True.intro⟩, step108341⟩, True.intro⟩, True.intro⟩, step108342⟩, True.intro⟩, step108343⟩, step108344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87839 : Forces 17 181 15 [1,3,0,12,0,8,0,10,0,14,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(397,p 0x430a0c58e628c98941728e622414834618830c2),(133,p 0x430a0c58d628c98941728e622414834618830c2),(331,p 0x42d98c58c628b94941320e61e314824418820c2),(132,p 0x42d98c58c628b94941120e61a314824418820c2),(133,p 0x1f64c62ca92941120e61a294824418820c2),(66,p 0x318c12948739c18c6)] ?_
  decide +kernel

theorem step87840 : Forces 17 181 15 [1,3,0,12,0,8,0,10,0,0,9,14,0,6,5,2] [] Required := by
  refine priced 10005 [(194,p 0x42835841ab3ac98941728e622414834618830c2),(389,p 0x42835841ab36c98941728e622414834618830c2),(97,p 0x42835841ab36c96941524e622394834618830c2),(194,p 0x2135ac2ea92941120e61a294824418820c2),(679,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step87841 : Forces 17 181 15 [1,3,0,12,0,8,0,10,0,0,9,0,14,6,5,2] [] Required := by
  refine priced 9998 [(482,p 0x21418b36c96941728e622394834618830c2),(120,p 0x21418b32b96941524e62239482c518828c2),(121,p 0x21358b32b96941324e61e314824418820c2),(321,p 0x1d318b2eb94941320e61e314824418820c2),(80,p 0x19318b2ea9294111ce61a314824418820c2)] ?_
  decide +kernel

theorem step71358 : Forces 17 181 14 [1,3,0,12,0,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87835⟩, True.intro⟩, step87836⟩, True.intro⟩, step87837⟩, True.intro⟩, step87838⟩, step87839⟩, True.intro⟩, step87840⟩, step87841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52516 : Forces 17 181 13 [1,3,0,12,0,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71358
  decide +kernel

theorem step52517 : Forces 17 181 13 [1,3,0,0,12,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x861418b3ac96941728e612729134618830c2),(666,p 0x3663185d325280e73891c318818c2)] ?_
  decide +kernel

theorem step52518 : Forces 17 181 13 [1,3,0,0,0,8,12,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x861418b3ac98940b49c524c4d134618830c2),(416,p 0x42e98c5995ca4a04a4e3cd24418820c2),(834,p 0x1d64c62cba64a503491c318818c2),(833,p 0x2108)] ?_
  decide +kernel

theorem step87842 : Forces 17 181 15 [1,3,0,0,0,8,0,10,12,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629231482e51cc4cf34618830c2),(4,p 0x861418b3662922d482e51cc44f34618830c2),(12,p 0x861398b3662922d482a49cc44f34518828c2),(8,p 0x85b318b325a9229482641cc3cb24418820c2),(4,p 0x36c98c59729492239cc3491c318818c2),(2,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step87843 : Forces 17 181 15 [1,3,14,0,0,8,0,10,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step108345 : Forces 17 181 16 [1,3,0,14,0,8,0,10,12,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step108346 : Forces 17 181 16 [1,3,15,14,0,8,0,10,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step108347 : Forces 17 181 16 [1,3,0,14,15,8,0,10,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062cd98a48c520b94730939439c834618830c2),(208,p 0x2185062cc98a48b520a92730839439c834618830c2),(417,p 0x10b6631664b52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step108348 : Forces 17 181 16 [1,3,0,14,0,8,15,10,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x2185062cd98a48c5205a8e294626414834618830c2),(641,p 0x85d318b325a9229481e314824418820c2),(128,p 0x85b318b325a9229481e314824418820c2),(128,p 0x42c98c59729491a294824418820c2)] ?_
  decide +kernel

theorem step108349 : Forces 17 181 16 [1,3,0,14,0,8,0,10,12,15,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step136577 : Forces 17 181 17 [1,3,0,14,0,8,0,10,12,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step160859 : Forces 17 181 18 [1,3,16,14,0,8,0,10,12,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c520b9473131ca40c51862883142),(4,p 0x10a0d6106acd98a48b520b9473111ca40c51862883142),(12,p 0x10a0d60e6acd98a48b520a9273111ca40c51852882942),(8,p 0x109ad6192d4914a41320e61e2948),(4,p 0x35ad2e5292447398314a),(2,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step160860 : Forces 17 181 18 [1,3,16,14,17,8,0,10,12,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c8)] ?_
  decide +kernel

theorem step173407 : Forces 17 181 19 [1,3,16,14,0,8,17,10,12,0,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step173408 : Forces 17 181 19 [1,3,16,14,18,8,17,10,12,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c)] ?_
  decide +kernel

theorem step173409 : Forces 17 181 19 [1,3,16,14,0,8,17,10,12,18,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step173410 : Forces 17 181 19 [1,3,16,14,0,8,17,10,12,0,9,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step160861 : Forces 17 181 18 [1,3,16,14,0,8,17,10,12,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173409⟩, True.intro⟩, True.intro⟩, step173410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160862 : Forces 17 181 18 [1,3,16,14,0,8,0,10,12,17,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d58d6a8b9473111ca40c51862883142),(555,p 0x109ad61320e61a3148),(556,p 0x739c294a)] ?_
  decide +kernel

theorem step160863 : Forces 17 181 18 [1,3,16,14,0,8,0,10,12,0,9,15,17,6,5,2] [] Required := by
  refine collision 2 4 12 16 30 ?_
  decide +kernel

theorem step136578 : Forces 17 181 17 [1,3,16,14,0,8,0,10,12,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160860⟩, True.intro⟩, step160861⟩, True.intro⟩, True.intro⟩, step160862⟩, True.intro⟩, True.intro⟩, step160863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136579 : Forces 17 181 17 [1,3,0,14,16,8,0,10,12,0,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step136580 : Forces 17 181 17 [1,3,0,14,0,8,16,10,12,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step136581 : Forces 17 181 17 [1,3,0,14,0,8,0,10,12,16,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835841ab1ad51728e626394834618830c2),(555,p 0x109ad61320e61a314824418820c2)] ?_
  decide +kernel

theorem step136582 : Forces 17 181 17 [1,3,0,14,0,8,0,10,12,0,9,15,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step108350 : Forces 17 181 16 [1,3,0,14,0,8,0,10,12,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136578⟩, True.intro⟩, step136579⟩, True.intro⟩, step136580⟩, True.intro⟩, True.intro⟩, step136581⟩, True.intro⟩, True.intro⟩, step136582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108351 : Forces 17 181 16 [1,3,0,14,0,8,0,10,12,0,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(152,p 0x10a0c59d314916a41728e626414834618830c2),(303,p 0x10a0c599314916a41524e622394834618830c2),(303,p 0x109ac5992d4916a41324e61e314824418820c2),(454,p 0xe98c5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step87844 : Forces 17 181 15 [1,3,0,14,0,8,0,10,12,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108346⟩, True.intro⟩, step108347⟩, True.intro⟩, step108348⟩, True.intro⟩, True.intro⟩, step108349⟩, True.intro⟩, step108350⟩, step108351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87845 : Forces 17 181 15 [1,3,0,0,14,8,0,10,12,0,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step87846 : Forces 17 181 15 [1,3,0,0,0,8,14,10,12,0,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step87847 : Forces 17 181 15 [1,3,0,0,0,8,0,10,12,14,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(45,p 0x430a0c58e628631231882e51cc4cf34618830c2),(450,p 0x430a0c58d628631231882e51cc4cf34618830c2),(46,p 0x430a0c58d628631231882e51cc44f34618830c2),(135,p 0x10ba6316318a2641cc3cd24418820c2),(315,p 0x10b66316318a2641cc34d24418820c2),(180,p 0x759318b2239cc3491c318818c2),(90,p 0x74c63039ce3491c318818c2)] ?_
  decide +kernel

theorem step108352 : Forces 17 181 16 [1,3,0,0,0,8,0,10,12,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629231482e51cc4cf34618830c2),(4,p 0x42835841ab3662922d482e51cc44f34618830c2),(12,p 0x42835839ab3662922d482a49cc44f34518828c2),(8,p 0x2135ac325a9229482641cc3cb24418820c2),(4,p 0x1ad69729492239cc3491c318818c2),(2,p 0x1ad68a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step108353 : Forces 17 181 16 [1,3,15,0,0,8,0,10,12,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452941ce7162108)] ?_
  decide +kernel

theorem step136583 : Forces 17 181 17 [1,3,0,15,0,8,0,10,12,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step136584 : Forces 17 181 17 [1,3,16,15,0,8,0,10,12,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step136585 : Forces 17 181 17 [1,3,0,15,16,8,0,10,12,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step160864 : Forces 17 181 18 [1,3,0,15,0,8,16,10,12,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step173411 : Forces 17 181 19 [1,3,17,15,0,8,16,10,12,0,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step173412 : Forces 17 181 19 [1,3,17,15,18,8,16,10,12,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step177090 : Forces 17 181 20 [1,3,17,15,0,8,16,10,12,18,9,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177091 : Forces 17 181 20 [1,3,17,15,19,8,16,10,12,18,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step177092 : Forces 17 181 20 [1,3,17,15,0,8,16,10,12,18,9,14,19,6,5,2] [] Required := by
  refine collision 2 4 12 16 32 ?_
  decide +kernel

theorem step173413 : Forces 17 181 19 [1,3,17,15,0,8,16,10,12,18,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173414 : Forces 17 181 19 [1,3,17,15,0,8,16,10,12,0,9,14,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step160865 : Forces 17 181 18 [1,3,17,15,0,8,16,10,12,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173413⟩, True.intro⟩, True.intro⟩, step173414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160866 : Forces 17 181 18 [1,3,0,15,17,8,16,10,12,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314916a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step160867 : Forces 17 181 18 [1,3,0,15,0,8,16,10,12,17,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160868 : Forces 17 181 18 [1,3,0,15,0,8,16,10,12,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step136586 : Forces 17 181 17 [1,3,0,15,0,8,16,10,12,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160865⟩, True.intro⟩, step160866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160867⟩, True.intro⟩, True.intro⟩, step160868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136587 : Forces 17 181 17 [1,3,0,15,0,8,0,10,12,16,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1ad51728e626394834618830c2),(222,p 0x109cd61320e61a294824418820c2),(222,p 0x739c18c6)] ?_
  decide +kernel

theorem step136588 : Forces 17 181 17 [1,3,0,15,0,8,0,10,12,0,9,14,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step108354 : Forces 17 181 16 [1,3,0,15,0,8,0,10,12,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136584⟩, True.intro⟩, step136585⟩, True.intro⟩, step136586⟩, True.intro⟩, True.intro⟩, step136587⟩, True.intro⟩, True.intro⟩, step136588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108355 : Forces 17 181 16 [1,3,0,0,15,8,0,10,12,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step108356 : Forces 17 181 16 [1,3,0,0,0,8,15,10,12,0,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step108357 : Forces 17 181 16 [1,3,0,0,0,8,0,10,12,15,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x8506b0835639aa2e51cc44f34618830c2),(344,p 0x35ad2239cc3491c318818c2),(345,p 0x739c59218c6),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step108358 : Forces 17 181 16 [1,3,0,0,0,8,0,10,12,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629231482e51cc4cf34618830c2),(4,p 0x3662922d482e51cc44f34618830c2),(12,p 0x3662922d482a49cc44f34518828c2),(8,p 0x325a9229482641cc3cb24418820c2),(4,p 0x1729492239cc3491c318818c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step87848 : Forces 17 181 15 [1,3,0,0,0,8,0,10,12,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108353⟩, step108354⟩, step108355⟩, True.intro⟩, step108356⟩, True.intro⟩, True.intro⟩, step108357⟩, True.intro⟩, True.intro⟩, step108358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87849 : Forces 17 181 15 [1,3,0,0,0,8,0,10,12,0,9,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662922d482e51cc44f34618830c2),(666,p 0xc98c59729492239cc3491c318818c2)] ?_
  decide +kernel

theorem step71359 : Forces 17 181 14 [1,3,0,0,0,8,0,10,12,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87843⟩, step87844⟩, step87845⟩, True.intro⟩, step87846⟩, True.intro⟩, True.intro⟩, step87847⟩, True.intro⟩, step87848⟩, step87849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52519 : Forces 17 181 13 [1,3,0,0,0,8,0,10,12,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71359
  decide +kernel

theorem step87850 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step87851 : Forces 17 181 15 [1,3,14,0,0,8,0,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step108359 : Forces 17 181 16 [1,3,0,14,0,8,0,10,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e626394834618830c2),(4,p 0x430a0c58d628c96941728e622394834618830c2),(12,p 0x4309cc58d628c96941524e622394834518828c2),(8,p 0x42d98c58c628b94941320e61e294824418820c2),(4,p 0x1b64c62c5252447398314a1c318818c2),(2,p 0x1b318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step108360 : Forces 17 181 16 [1,3,15,14,0,8,0,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c294a)] ?_
  decide +kernel

theorem step108361 : Forces 17 181 16 [1,3,0,14,15,8,0,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c731464c4a0b94730939441c834618830c2),(513,p 0x10b66316318a2e525044839839ca24418820c2),(256,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step108362 : Forces 17 181 16 [1,3,0,14,0,8,15,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c731464c4a05a4e292622414834618830c2),(476,p 0x10b66316318a2e525025271e314824418820c2),(159,p 0x85b318b18c51729281e314824418820c2),(159,p 0x36c98c5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step108363 : Forces 17 181 16 [1,3,0,14,0,8,0,10,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c7314318918c41728e626414834618830c2),(159,p 0x85b318b18c51320e61e314824418820c2),(317,p 0x85b318b18c51120e61a314824418820c2),(159,p 0x85b318b18c51120e61a294824418820c2),(159,p 0xdb26316447398314a1c318818c2)] ?_
  decide +kernel

theorem step108364 : Forces 17 181 16 [1,3,0,14,0,8,0,10,0,12,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(673,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(96,p 0x84d6b0b94941120e61a294824418820c2),(96,p 0xd6b44a523c7398294a1c318818c2),(193,p 0x12948739c294a1c318818c2),(480,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step108365 : Forces 17 181 16 [1,3,0,14,0,8,0,10,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step87852 : Forces 17 181 15 [1,3,0,14,0,8,0,10,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108360⟩, True.intro⟩, step108361⟩, True.intro⟩, step108362⟩, True.intro⟩, step108363⟩, True.intro⟩, True.intro⟩, step108364⟩, step108365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87853 : Forces 17 181 15 [1,3,0,0,14,8,0,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(175,p 0x430a0c58f628c98941728e612729134618830c2),(351,p 0x430a0c58e628c98941728e612729134618830c2),(351,p 0x42d98c58c628b94941120e60e728d24418820c2),(176,p 0x3a63185494a088e73091c318818c2),(351,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step108366 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49c524c4cf34618830c2),(4,p 0x430a0c58d628c96940b49c524c44f34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c44f34518828c2),(8,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(4,p 0x1b64c62c52523491c318818c2),(2,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step108367 : Forces 17 181 16 [1,3,15,0,0,8,14,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step136589 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step136590 : Forces 17 181 17 [1,3,16,15,0,8,14,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step136591 : Forces 17 181 17 [1,3,0,15,16,8,14,10,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step136592 : Forces 17 181 17 [1,3,0,15,0,8,14,10,16,12,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(334,p 0x10ba6316318a1e314824418820c2),(666,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step136593 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,12,9,16,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac835464c4a05a4e2d2626414834618830c2),(1,p 0x10a0d6106ac735464c4a05a4e2d2626414834618830c2),(3,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136594 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,12,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108368 : Forces 17 181 16 [1,3,0,15,0,8,14,10,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136590⟩, True.intro⟩, step136591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136592⟩, True.intro⟩, True.intro⟩, step136593⟩, step136594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108369 : Forces 17 181 16 [1,3,0,0,15,8,14,10,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(317,p 0x2185062c731464c4a05a4e292612929134618830c2),(318,p 0x2185062c731464b4a05a4e292612929134618830c2),(317,p 0x74c630a92940b1c318818c2),(477,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step108370 : Forces 17 181 16 [1,3,0,0,0,8,14,10,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 10007 [(163,p 0x861418b20c50e62463104d13c618830c2),(81,p 0x861418b1cc50c62463104d13c618830c2),(163,p 0x861418b1cc50c62463104d134618830c2),(406,p 0x216cc62c63143cd24418820c2),(813,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step108371 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step108372 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step87854 : Forces 17 181 15 [1,3,0,0,0,8,14,10,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108367⟩, step108368⟩, step108369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108370⟩, True.intro⟩, True.intro⟩, step108371⟩, step108372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87855 : Forces 17 181 15 [1,3,0,0,0,8,0,10,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58e628631231882e51cc4d134618830c2),(476,p 0x10b66316318a2241cc34d24418820c2),(477,p 0x759318b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step87856 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51931282e51cc44f34618830c2),(357,p 0x94a439ce2c91c318818c2),(358,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step87857 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,12,9,0,14,6,5,2] [] Required := by
  refine priced 10003 [(243,p 0x21418b20c51931282e51cc4d134618830c2),(81,p 0x21418b1cc5192d282a51cc44f34618830c2),(405,p 0x21358b18c5172d282641cc3cd2c418820c2),(405,p 0xc98c59525282239cc34b1c318818c2),(283,p 0x18c61525282239cc34b1c318818c2),(405,p 0x631829292239cc3491c318818c2)] ?_
  decide +kernel

theorem step71360 : Forces 17 181 14 [1,3,0,0,0,8,0,10,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87851⟩, step87852⟩, step87853⟩, True.intro⟩, step87854⟩, True.intro⟩, step87855⟩, True.intro⟩, True.intro⟩, step87856⟩, step87857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52520 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71360
  decide +kernel

theorem step52521 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,0,9,12,0,6,5,2] [] Required := by
  refine priced 10001 [(118,p 0x8506b0835675931282e51cc4d134618830c2),(117,p 0x8506b0835675931282e51cc45134618830c2),(118,p 0x8506b0835675931282e51cc44f34618830c2),(353,p 0x8506b083566d931282a51cc44f34618830c2),(235,p 0x6b5a5d325282239cc2c91c318818c2),(235,p 0x6b5a55325282239cc2c91c318818c2),(118,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step52522 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,0,9,0,12,6,5,2] [] Required := by
  refine priced 10000 [(401,p 0x4283167592d282e51cc4d134618830c2),(28,p 0x4283167592d282a49cc44f34618830c2),(85,p 0x4283166d92d282a49cc44f34618830c2),(28,p 0x4283166d92d282a49cc3cd24418820c2),(317,p 0x3a63165d729282241cc34d24418820c2),(11,p 0x3a63165d525282239cc34b1c318818c2),(249,p 0x3663165d525282239cc34b1c318818c2),(67,p 0x3663165d525282239cc2c91c318818c2),(260,p 0x63185d525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step28714 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52515⟩, step52516⟩, step52517⟩, True.intro⟩, step52518⟩, True.intro⟩, step52519⟩, step52520⟩, True.intro⟩, step52521⟩, step52522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11688 : Forces 17 181 11 [1,3,0,0,0,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28714
  decide +kernel

theorem step52523 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step52524 : Forces 17 181 13 [1,3,12,0,0,8,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5111ce7162108)] ?_
  decide +kernel

end Pure17L181
