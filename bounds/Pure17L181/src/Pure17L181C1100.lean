import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90450 : Forces 17 181 15 [1,3,0,0,0,10,9,0,12,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step90451 : Forces 17 181 15 [1,3,14,0,0,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step113833 : Forces 17 181 16 [1,3,0,14,0,10,9,0,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113834 : Forces 17 181 16 [1,3,15,14,0,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step113835 : Forces 17 181 16 [1,3,0,14,15,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(370,p 0x2185062ce98a4972d0714830941442083c718838c2),(186,p 0x2185062cd98a4972d07148309414420834618830c2),(185,p 0x10c283166cc524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step144311 : Forces 17 181 17 [1,3,0,14,0,10,9,15,12,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144312 : Forces 17 181 17 [1,3,16,14,0,10,9,15,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step144313 : Forces 17 181 17 [1,3,0,14,16,10,9,15,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step144314 : Forces 17 181 17 [1,3,0,14,0,10,9,15,12,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step144315 : Forces 17 181 17 [1,3,0,14,0,10,9,15,12,0,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144316 : Forces 17 181 17 [1,3,0,14,0,10,9,15,12,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113836 : Forces 17 181 16 [1,3,0,14,0,10,9,15,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144312⟩, True.intro⟩, step144313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144314⟩, True.intro⟩, step144315⟩, step144316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144317 : Forces 17 181 17 [1,3,0,14,0,10,9,0,12,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144318 : Forces 17 181 17 [1,3,16,14,0,10,9,0,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step144319 : Forces 17 181 17 [1,3,0,14,16,10,9,0,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step144320 : Forces 17 181 17 [1,3,0,14,0,10,9,16,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step167034 : Forces 17 181 18 [1,3,0,14,0,10,9,0,12,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167035 : Forces 17 181 18 [1,3,17,14,0,10,9,0,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step167036 : Forces 17 181 18 [1,3,0,14,17,10,9,0,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step175735 : Forces 17 181 19 [1,3,0,14,0,10,9,17,12,15,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175736 : Forces 17 181 19 [1,3,18,14,0,10,9,17,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step175737 : Forces 17 181 19 [1,3,0,14,18,10,9,17,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step175738 : Forces 17 181 19 [1,3,0,14,0,10,9,17,12,15,8,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step167037 : Forces 17 181 18 [1,3,0,14,0,10,9,17,12,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175736⟩, True.intro⟩, step175737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167038 : Forces 17 181 18 [1,3,0,14,0,10,9,0,12,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step144321 : Forces 17 181 17 [1,3,0,14,0,10,9,0,12,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167035⟩, True.intro⟩, step167036⟩, True.intro⟩, True.intro⟩, step167037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144322 : Forces 17 181 17 [1,3,0,14,0,10,9,0,12,15,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113837 : Forces 17 181 16 [1,3,0,14,0,10,9,0,12,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144318⟩, True.intro⟩, step144319⟩, True.intro⟩, True.intro⟩, step144320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144321⟩, step144322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144323 : Forces 17 181 17 [1,3,0,14,0,10,9,0,12,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144324 : Forces 17 181 17 [1,3,16,14,0,10,9,0,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step144325 : Forces 17 181 17 [1,3,0,14,16,10,9,0,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 10006 [(194,p 0x10a0d6106ad09aa4992d0716830941442083c718838c2),(389,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(97,p 0x8506b083566cc524b948389418420a34618830c2),(97,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step167039 : Forces 17 181 18 [1,3,0,14,0,10,9,16,12,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167040 : Forces 17 181 18 [1,3,17,14,0,10,9,16,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step167041 : Forces 17 181 18 [1,3,0,14,17,10,9,16,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167042 : Forces 17 181 18 [1,3,0,14,0,10,9,16,12,17,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167043 : Forces 17 181 18 [1,3,0,14,0,10,9,16,12,0,8,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step144326 : Forces 17 181 17 [1,3,0,14,0,10,9,16,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167040⟩, True.intro⟩, step167041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167042⟩, True.intro⟩, True.intro⟩, step167043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167044 : Forces 17 181 18 [1,3,0,14,0,10,9,0,12,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167045 : Forces 17 181 18 [1,3,17,14,0,10,9,0,12,16,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step167046 : Forces 17 181 18 [1,3,0,14,17,10,9,0,12,16,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step167047 : Forces 17 181 18 [1,3,0,14,0,10,9,17,12,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step167048 : Forces 17 181 18 [1,3,0,14,0,10,9,0,12,16,8,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step144327 : Forces 17 181 17 [1,3,0,14,0,10,9,0,12,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167045⟩, True.intro⟩, step167046⟩, True.intro⟩, True.intro⟩, step167047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144328 : Forces 17 181 17 [1,3,0,14,0,10,9,0,12,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113838 : Forces 17 181 16 [1,3,0,14,0,10,9,0,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144324⟩, True.intro⟩, step144325⟩, True.intro⟩, True.intro⟩, step144326⟩, True.intro⟩, step144327⟩, True.intro⟩, True.intro⟩, step144328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113839 : Forces 17 181 16 [1,3,0,14,0,10,9,0,12,0,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c59b31492e5a0e25062239482c518828c2),(953,p 0xe98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90452 : Forces 17 181 15 [1,3,0,14,0,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113834⟩, True.intro⟩, step113835⟩, True.intro⟩, True.intro⟩, step113836⟩, True.intro⟩, step113837⟩, True.intro⟩, step113838⟩, step113839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113840 : Forces 17 181 16 [1,3,0,0,14,10,9,0,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step113841 : Forces 17 181 16 [1,3,15,0,14,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step113842 : Forces 17 181 16 [1,3,0,15,14,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(370,p 0x2185062ce98a4972d0714830941442083c718838c2),(186,p 0x2185062cd98a4972d07148309414420834618830c2),(185,p 0x10c283166cc524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step113843 : Forces 17 181 16 [1,3,0,0,14,10,9,15,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step144329 : Forces 17 181 17 [1,3,0,0,14,10,9,0,12,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step144330 : Forces 17 181 17 [1,3,16,0,14,10,9,0,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step144331 : Forces 17 181 17 [1,3,0,16,14,10,9,0,12,15,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(317,p 0x10c28316418a1ac4992d0716830941442083c718838c2),(159,p 0x10c28316398a18c4992d0716830941442083c718838c2),(476,p 0x216cc62c63144c941c420c24418820c2)] ?_
  decide +kernel

theorem step144332 : Forces 17 181 17 [1,3,0,0,14,10,9,16,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step144333 : Forces 17 181 17 [1,3,0,0,14,10,9,0,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step144334 : Forces 17 181 17 [1,3,0,0,14,10,9,0,12,15,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113844 : Forces 17 181 16 [1,3,0,0,14,10,9,0,12,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144330⟩, step144331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144333⟩, step144334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113845 : Forces 17 181 16 [1,3,0,0,14,10,9,0,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x2141ac20d5a13549325a0e2d061282913c718838c2),(1,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(5,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(4,p 0x6b5a2d4a1084091c318818c2)] ?_
  decide +kernel

theorem step113846 : Forces 17 181 16 [1,3,0,0,14,10,9,0,12,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b31492e5a0e290610828f34618830c2),(666,p 0x3263165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step90453 : Forces 17 181 15 [1,3,0,0,14,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113841⟩, step113842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113843⟩, True.intro⟩, step113844⟩, True.intro⟩, step113845⟩, step113846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113847 : Forces 17 181 16 [1,3,0,0,0,10,9,14,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step113848 : Forces 17 181 16 [1,3,15,0,0,10,9,14,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step144335 : Forces 17 181 17 [1,3,0,15,0,10,9,14,12,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144336 : Forces 17 181 17 [1,3,16,15,0,10,9,14,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step144337 : Forces 17 181 17 [1,3,0,15,16,10,9,14,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step144338 : Forces 17 181 17 [1,3,0,15,0,10,9,14,12,16,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58e6286312318826414834618830c2),(476,p 0x10b66316318a1e294824418820c2),(477,p 0x1d64c62c314a1c318818c2)] ?_
  decide +kernel

theorem step167049 : Forces 17 181 18 [1,3,0,15,0,10,9,14,12,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167050 : Forces 17 181 18 [1,3,17,15,0,10,9,14,12,0,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 35 ?_
  decide +kernel

theorem step167051 : Forces 17 181 18 [1,3,0,15,17,10,9,14,12,0,8,16,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step175739 : Forces 17 181 19 [1,3,0,15,0,10,9,14,12,17,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175740 : Forces 17 181 19 [1,3,18,15,0,10,9,14,12,17,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step175741 : Forces 17 181 19 [1,3,0,15,18,10,9,14,12,17,8,16,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step175742 : Forces 17 181 19 [1,3,0,15,0,10,9,14,12,17,8,16,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step167052 : Forces 17 181 18 [1,3,0,15,0,10,9,14,12,17,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175740⟩, True.intro⟩, step175741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167053 : Forces 17 181 18 [1,3,0,15,0,10,9,14,12,0,8,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144339 : Forces 17 181 17 [1,3,0,15,0,10,9,14,12,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167050⟩, True.intro⟩, step167051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167052⟩, True.intro⟩, True.intro⟩, step167053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144340 : Forces 17 181 17 [1,3,0,15,0,10,9,14,12,0,8,0,16,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42831664b5245a9029472239482c518828c2),(1333,p 0x3263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step113849 : Forces 17 181 16 [1,3,0,15,0,10,9,14,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144336⟩, True.intro⟩, step144337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144338⟩, True.intro⟩, step144339⟩, step144340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113850 : Forces 17 181 16 [1,3,0,0,15,10,9,14,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x10c283166cc5245a902d4714a31134618830c2),(1,p 0x10c283166cc5245a902d4714a30f34618830c2),(1,p 0x10c2831664c5245a902d4714a30f34618830c2),(2,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step113851 : Forces 17 181 16 [1,3,0,0,0,10,9,14,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step113852 : Forces 17 181 16 [1,3,0,0,0,10,9,14,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step113853 : Forces 17 181 16 [1,3,0,0,0,10,9,14,12,0,8,0,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90454 : Forces 17 181 15 [1,3,0,0,0,10,9,14,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113848⟩, step113849⟩, step113850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113851⟩, True.intro⟩, step113852⟩, step113853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113854 : Forces 17 181 16 [1,3,0,0,0,10,9,0,12,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step113855 : Forces 17 181 16 [1,3,15,0,0,10,9,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step144341 : Forces 17 181 17 [1,3,0,15,0,10,9,0,12,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144342 : Forces 17 181 17 [1,3,16,15,0,10,9,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step144343 : Forces 17 181 17 [1,3,0,15,16,10,9,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step167054 : Forces 17 181 18 [1,3,0,15,0,10,9,16,12,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step167055 : Forces 17 181 18 [1,3,17,15,0,10,9,16,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step167056 : Forces 17 181 18 [1,3,0,15,17,10,9,16,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step167057 : Forces 17 181 18 [1,3,0,15,0,10,9,16,12,14,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167058 : Forces 17 181 18 [1,3,0,15,0,10,9,16,12,14,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step144344 : Forces 17 181 17 [1,3,0,15,0,10,9,16,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167055⟩, True.intro⟩, step167056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167057⟩, step167058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167059 : Forces 17 181 18 [1,3,0,15,0,10,9,0,12,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167060 : Forces 17 181 18 [1,3,17,15,0,10,9,0,12,14,8,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step167061 : Forces 17 181 18 [1,3,0,15,17,10,9,0,12,14,8,16,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4992d0716830941442083c718838c2),(588,p 0x842018c6),(589,p 0x18c6)] ?_
  decide +kernel

theorem step167062 : Forces 17 181 18 [1,3,0,15,0,10,9,17,12,14,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step167063 : Forces 17 181 18 [1,3,0,15,0,10,9,0,12,14,8,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step144345 : Forces 17 181 17 [1,3,0,15,0,10,9,0,12,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167060⟩, True.intro⟩, step167061⟩, True.intro⟩, True.intro⟩, step167062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144346 : Forces 17 181 17 [1,3,0,15,0,10,9,0,12,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113856 : Forces 17 181 16 [1,3,0,15,0,10,9,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144342⟩, True.intro⟩, step144343⟩, True.intro⟩, True.intro⟩, step144344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144345⟩, step144346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113857 : Forces 17 181 16 [1,3,0,0,15,10,9,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step113858 : Forces 17 181 16 [1,3,0,0,0,10,9,15,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step113859 : Forces 17 181 16 [1,3,0,0,0,10,9,0,12,14,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(769,p 0xd6b442102c91c318818c2),(513,p 0x84202108)] ?_
  decide +kernel

theorem step113860 : Forces 17 181 16 [1,3,0,0,0,10,9,0,12,14,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90455 : Forces 17 181 15 [1,3,0,0,0,10,9,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113855⟩, step113856⟩, step113857⟩, True.intro⟩, True.intro⟩, step113858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113859⟩, step113860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113861 : Forces 17 181 16 [1,3,0,0,0,10,9,0,12,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step113862 : Forces 17 181 16 [1,3,15,0,0,10,9,0,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step144347 : Forces 17 181 17 [1,3,0,15,0,10,9,0,12,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144348 : Forces 17 181 17 [1,3,16,15,0,10,9,0,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step144349 : Forces 17 181 17 [1,3,0,15,16,10,9,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 10006 [(194,p 0x10a0d6106ad09aa4992d0716830941442083c718838c2),(389,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(97,p 0x8506b083566cc524b948389418420a34618830c2),(97,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step167064 : Forces 17 181 18 [1,3,0,15,0,10,9,16,12,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167065 : Forces 17 181 18 [1,3,17,15,0,10,9,16,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step167066 : Forces 17 181 18 [1,3,0,15,17,10,9,16,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c3c618830c2)] ?_
  decide +kernel

theorem step167067 : Forces 17 181 18 [1,3,0,15,0,10,9,16,12,17,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167068 : Forces 17 181 18 [1,3,0,15,0,10,9,16,12,0,8,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step144350 : Forces 17 181 17 [1,3,0,15,0,10,9,16,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167065⟩, True.intro⟩, step167066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167067⟩, True.intro⟩, True.intro⟩, step167068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167069 : Forces 17 181 18 [1,3,0,15,0,10,9,0,12,16,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167070 : Forces 17 181 18 [1,3,17,15,0,10,9,0,12,16,8,14,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step167071 : Forces 17 181 18 [1,3,0,15,17,10,9,0,12,16,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step167072 : Forces 17 181 18 [1,3,0,15,0,10,9,17,12,16,8,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step167073 : Forces 17 181 18 [1,3,0,15,0,10,9,0,12,16,8,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step144351 : Forces 17 181 17 [1,3,0,15,0,10,9,0,12,16,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167070⟩, True.intro⟩, step167071⟩, True.intro⟩, True.intro⟩, step167072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144352 : Forces 17 181 17 [1,3,0,15,0,10,9,0,12,0,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113863 : Forces 17 181 16 [1,3,0,15,0,10,9,0,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144348⟩, True.intro⟩, step144349⟩, True.intro⟩, True.intro⟩, step144350⟩, True.intro⟩, step144351⟩, True.intro⟩, True.intro⟩, step144352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113864 : Forces 17 181 16 [1,3,0,0,15,10,9,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x2141ac20d5a13549325a0e2d061282913c718838c2),(1,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(5,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(4,p 0x6b5a2d4a1084091c318818c2)] ?_
  decide +kernel

theorem step144353 : Forces 17 181 17 [1,3,0,0,0,10,9,15,12,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c44f34618830c2),(12,p 0x10a0d60e6acd98a48b520528e44f34518828c2),(8,p 0x426b5864b52452903cb24418820c2),(4,p 0x35ad2e52923491c318818c2),(2,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step144354 : Forces 17 181 17 [1,3,16,0,0,10,9,15,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step167074 : Forces 17 181 18 [1,3,0,16,0,10,9,15,12,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167075 : Forces 17 181 18 [1,3,17,16,0,10,9,15,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 36 ?_
  decide +kernel

theorem step167076 : Forces 17 181 18 [1,3,0,16,17,10,9,15,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step167077 : Forces 17 181 18 [1,3,0,16,0,10,9,15,12,17,8,14,0,6,5,2] [] Required := by
  refine priced 5002 [(230,p 0x8506b0835639aa26414834618830c2),(115,p 0x42835841ab2239482c518828c2),(402,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step167078 : Forces 17 181 18 [1,3,0,16,0,10,9,15,12,0,8,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xd98a48c5205a8e294626394834618830c2),(4,p 0xd98a48b5205a8e294622394834618830c2),(12,p 0x6cc5245a90294722394834518828c2),(8,p 0x325a9229481e294824418820c2),(4,p 0x5ca524314a1c318818c2),(2,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step144355 : Forces 17 181 17 [1,3,0,16,0,10,9,15,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167075⟩, True.intro⟩, step167076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167077⟩, True.intro⟩, True.intro⟩, step167078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144356 : Forces 17 181 17 [1,3,0,0,16,10,9,15,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc52462902d4714a30f34618830c2),(370,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step144357 : Forces 17 181 17 [1,3,0,0,0,10,9,15,12,16,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step144358 : Forces 17 181 17 [1,3,0,0,0,10,9,15,12,0,8,14,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113865 : Forces 17 181 16 [1,3,0,0,0,10,9,15,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144354⟩, step144355⟩, step144356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144357⟩, True.intro⟩, True.intro⟩, step144358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113866 : Forces 17 181 16 [1,3,0,0,0,10,9,0,12,15,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(769,p 0xd6b442102c91c318818c2),(513,p 0x84202108)] ?_
  decide +kernel

theorem step113867 : Forces 17 181 16 [1,3,0,0,0,10,9,0,12,0,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step90456 : Forces 17 181 15 [1,3,0,0,0,10,9,0,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113862⟩, step113863⟩, step113864⟩, True.intro⟩, True.intro⟩, step113865⟩, True.intro⟩, step113866⟩, True.intro⟩, True.intro⟩, step113867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90457 : Forces 17 181 15 [1,3,0,0,0,10,9,0,12,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21398b325a9254941c4a0c3cd24418820c2),(1333,p 0xc98c597294926420e3491c318818c2),(667,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step71685 : Forces 17 181 14 [1,3,0,0,0,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90451⟩, step90452⟩, step90453⟩, True.intro⟩, True.intro⟩, step90454⟩, True.intro⟩, step90455⟩, True.intro⟩, step90456⟩, step90457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53617 : Forces 17 181 13 [1,3,0,0,0,10,9,0,12,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71685
  decide +kernel

theorem step53618 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(217,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(218,p 0x861418b20c51b64b41c5a0c4d13c618830c2),(435,p 0x85b318b18c51754941c420c3cd24418820c2),(434,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step53619 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566d95ca41c4a0c44f2c518828c2),(370,p 0xd6b4aa642102c91c318818c2),(2222,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step53620 : Forces 17 181 13 [1,3,0,0,0,10,9,0,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10002 [(444,p 0x4283166d95cb41c520c44f34618830c2),(223,p 0x42831665754941c4a0c3cd24418820c2),(444,p 0x3263165d54c841c420c3cb1c318818c2),(222,p 0x19318b2eaa2420e3491c318818c2),(445,p 0x318c2eaa2420e3491c318818c2)] ?_
  decide +kernel

end Pure17L181
