import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90722 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step90723 : Forces 17 181 15 [1,3,14,0,0,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step114414 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114415 : Forces 17 181 16 [1,3,15,14,0,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step145145 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step145146 : Forces 17 181 17 [1,3,16,14,15,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step167704 : Forces 17 181 18 [1,3,0,14,15,12,10,16,9,0,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c34618830c2),(4,p 0x430a0c59b314916a40b51c528c34618830c2),(12,p 0x2184e62cd98a48b520528e34518828c2),(8,p 0x10b6631664b524529024418820c2),(4,p 0x6d9318b2e52921c318818c2),(2,p 0x6cc63052941c318818c2)] ?_
  decide +kernel

theorem step167705 : Forces 17 181 18 [1,3,17,14,15,12,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step167706 : Forces 17 181 18 [1,3,0,14,15,12,10,16,9,17,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step167707 : Forces 17 181 18 [1,3,0,14,15,12,10,16,9,0,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step167708 : Forces 17 181 18 [1,3,0,14,15,12,10,16,9,0,8,0,17,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b314916a40b51c528c34618830c2),(333,p 0x36631664b524529024418820c2)] ?_
  decide +kernel

theorem step145147 : Forces 17 181 17 [1,3,0,14,15,12,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167706⟩, True.intro⟩, step167707⟩, step167708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167709 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167710 : Forces 17 181 18 [1,3,17,14,15,12,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x859318b264a0e)] ?_
  decide +kernel

theorem step167711 : Forces 17 181 18 [1,3,0,14,15,12,10,17,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step167712 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,16,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167713 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,16,8,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step145148 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167712⟩, step167713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167714 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step175886 : Forces 17 181 19 [1,3,17,14,15,12,10,0,9,0,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step175887 : Forces 17 181 19 [1,3,17,14,15,12,10,18,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step175888 : Forces 17 181 19 [1,3,17,14,15,12,10,0,9,18,8,16,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step175889 : Forces 17 181 19 [1,3,17,14,15,12,10,0,9,0,8,16,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step167715 : Forces 17 181 18 [1,3,17,14,15,12,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175887⟩, True.intro⟩, step175888⟩, True.intro⟩, True.intro⟩, step175889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167716 : Forces 17 181 18 [1,3,0,14,15,12,10,17,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step167717 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167718 : Forces 17 181 18 [1,3,0,14,15,12,10,0,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 3 6 10 13 41 ?_
  decide +kernel

theorem step145149 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167716⟩, True.intro⟩, step167717⟩, True.intro⟩, True.intro⟩, step167718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145150 : Forces 17 181 17 [1,3,0,14,15,12,10,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114416 : Forces 17 181 16 [1,3,0,14,15,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145147⟩, True.intro⟩, step145148⟩, True.intro⟩, step145149⟩, step145150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145151 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step145152 : Forces 17 181 17 [1,3,16,14,0,12,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 34 ?_
  decide +kernel

theorem step167719 : Forces 17 181 18 [1,3,0,14,16,12,10,15,9,0,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c34618830c2),(4,p 0x430a0c59b314916a40b51c528c34618830c2),(12,p 0x2184e62cd98a48b520528e34518828c2),(8,p 0x10b6631664b524529024418820c2),(4,p 0x6d9318b2e52921c318818c2),(2,p 0x6cc63052941c318818c2)] ?_
  decide +kernel

theorem step167720 : Forces 17 181 18 [1,3,17,14,16,12,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 34 ?_
  decide +kernel

theorem step167721 : Forces 17 181 18 [1,3,0,14,16,12,10,15,9,17,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167722 : Forces 17 181 18 [1,3,0,14,16,12,10,15,9,0,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167723 : Forces 17 181 18 [1,3,0,14,16,12,10,15,9,0,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145153 : Forces 17 181 17 [1,3,0,14,16,12,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167721⟩, True.intro⟩, step167722⟩, step167723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145154 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step145155 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step145156 : Forces 17 181 17 [1,3,0,14,0,12,10,15,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114417 : Forces 17 181 16 [1,3,0,14,0,12,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145152⟩, True.intro⟩, step145153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145154⟩, True.intro⟩, step145155⟩, step145156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145157 : Forces 17 181 17 [1,3,0,14,0,12,10,0,9,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step145158 : Forces 17 181 17 [1,3,16,14,0,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step167724 : Forces 17 181 18 [1,3,0,14,16,12,10,0,9,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167725 : Forces 17 181 18 [1,3,17,14,16,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x859318b264a0e)] ?_
  decide +kernel

theorem step175890 : Forces 17 181 19 [1,3,0,14,16,12,10,17,9,15,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step175891 : Forces 17 181 19 [1,3,18,14,16,12,10,17,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step175892 : Forces 17 181 19 [1,3,0,14,16,12,10,17,9,15,8,18,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step175893 : Forces 17 181 19 [1,3,0,14,16,12,10,17,9,15,8,0,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step167726 : Forces 17 181 18 [1,3,0,14,16,12,10,17,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175892⟩, step175893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175894 : Forces 17 181 19 [1,3,0,14,16,12,10,0,9,15,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175895 : Forces 17 181 19 [1,3,18,14,16,12,10,0,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step175896 : Forces 17 181 19 [1,3,0,14,16,12,10,18,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step175897 : Forces 17 181 19 [1,3,0,14,16,12,10,0,9,15,8,17,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step167727 : Forces 17 181 18 [1,3,0,14,16,12,10,0,9,15,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167728 : Forces 17 181 18 [1,3,0,14,16,12,10,0,9,15,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145159 : Forces 17 181 17 [1,3,0,14,16,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167727⟩, step167728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167729 : Forces 17 181 18 [1,3,0,14,0,12,10,16,9,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step167730 : Forces 17 181 18 [1,3,17,14,0,12,10,16,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step175898 : Forces 17 181 19 [1,3,0,14,17,12,10,16,9,15,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step175899 : Forces 17 181 19 [1,3,18,14,17,12,10,16,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step175900 : Forces 17 181 19 [1,3,0,14,17,12,10,16,9,15,8,18,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step175901 : Forces 17 181 19 [1,3,0,14,17,12,10,16,9,15,8,0,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167731 : Forces 17 181 18 [1,3,0,14,17,12,10,16,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175900⟩, step175901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167732 : Forces 17 181 18 [1,3,0,14,0,12,10,16,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step167733 : Forces 17 181 18 [1,3,0,14,0,12,10,16,9,15,8,0,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step145160 : Forces 17 181 17 [1,3,0,14,0,12,10,16,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167730⟩, True.intro⟩, step167731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167732⟩, step167733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145161 : Forces 17 181 17 [1,3,0,14,0,12,10,0,9,15,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145162 : Forces 17 181 17 [1,3,0,14,0,12,10,0,9,15,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114418 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145158⟩, True.intro⟩, step145159⟩, True.intro⟩, True.intro⟩, step145160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145161⟩, step145162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145163 : Forces 17 181 17 [1,3,0,14,0,12,10,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step145164 : Forces 17 181 17 [1,3,16,14,0,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step167734 : Forces 17 181 18 [1,3,0,14,16,12,10,0,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step175902 : Forces 17 181 19 [1,3,17,14,16,12,10,0,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step175903 : Forces 17 181 19 [1,3,17,14,16,12,10,18,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 28 ?_
  decide +kernel

theorem step175904 : Forces 17 181 19 [1,3,17,14,16,12,10,0,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 50 ?_
  decide +kernel

theorem step175905 : Forces 17 181 19 [1,3,17,14,16,12,10,0,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step167735 : Forces 17 181 18 [1,3,17,14,16,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175903⟩, True.intro⟩, step175904⟩, True.intro⟩, True.intro⟩, step175905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175906 : Forces 17 181 19 [1,3,0,14,16,12,10,17,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175907 : Forces 17 181 19 [1,3,18,14,16,12,10,17,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 36 ?_
  decide +kernel

theorem step175908 : Forces 17 181 19 [1,3,0,14,16,12,10,17,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step175909 : Forces 17 181 19 [1,3,0,14,16,12,10,17,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 5 8 11 14 39 ?_
  decide +kernel

theorem step167736 : Forces 17 181 18 [1,3,0,14,16,12,10,17,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175908⟩, True.intro⟩, True.intro⟩, step175909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175910 : Forces 17 181 19 [1,3,0,14,16,12,10,0,9,17,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175911 : Forces 17 181 19 [1,3,18,14,16,12,10,0,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step175912 : Forces 17 181 19 [1,3,0,14,16,12,10,18,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step175913 : Forces 17 181 19 [1,3,0,14,16,12,10,0,9,17,8,15,18,6,5,2] [] Required := by
  refine collision 3 7 10 15 52 ?_
  decide +kernel

theorem step167737 : Forces 17 181 18 [1,3,0,14,16,12,10,0,9,17,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167738 : Forces 17 181 18 [1,3,0,14,16,12,10,0,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145165 : Forces 17 181 17 [1,3,0,14,16,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167736⟩, True.intro⟩, step167737⟩, True.intro⟩, True.intro⟩, step167738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167739 : Forces 17 181 18 [1,3,0,14,0,12,10,16,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167740 : Forces 17 181 18 [1,3,17,14,0,12,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step175914 : Forces 17 181 19 [1,3,0,14,17,12,10,16,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175915 : Forces 17 181 19 [1,3,18,14,17,12,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 35 ?_
  decide +kernel

theorem step175916 : Forces 17 181 19 [1,3,0,14,17,12,10,16,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step175917 : Forces 17 181 19 [1,3,0,14,17,12,10,16,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167741 : Forces 17 181 18 [1,3,0,14,17,12,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175916⟩, True.intro⟩, True.intro⟩, step175917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167742 : Forces 17 181 18 [1,3,0,14,0,12,10,16,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step167743 : Forces 17 181 18 [1,3,0,14,0,12,10,16,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145166 : Forces 17 181 17 [1,3,0,14,0,12,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167740⟩, True.intro⟩, step167741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167742⟩, True.intro⟩, True.intro⟩, step167743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167744 : Forces 17 181 18 [1,3,0,14,0,12,10,0,9,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167745 : Forces 17 181 18 [1,3,17,14,0,12,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step167746 : Forces 17 181 18 [1,3,0,14,17,12,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step167747 : Forces 17 181 18 [1,3,0,14,0,12,10,17,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step167748 : Forces 17 181 18 [1,3,0,14,0,12,10,0,9,16,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145167 : Forces 17 181 17 [1,3,0,14,0,12,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167745⟩, True.intro⟩, step167746⟩, True.intro⟩, True.intro⟩, step167747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145168 : Forces 17 181 17 [1,3,0,14,0,12,10,0,9,0,8,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114419 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step145163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145164⟩, True.intro⟩, step145165⟩, True.intro⟩, True.intro⟩, step145166⟩, True.intro⟩, step145167⟩, True.intro⟩, True.intro⟩, step145168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114420 : Forces 17 181 16 [1,3,0,14,0,12,10,0,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c59b31492e5a0e25062239482c518828c2),(953,p 0xe98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90724 : Forces 17 181 15 [1,3,0,14,0,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114415⟩, True.intro⟩, step114416⟩, True.intro⟩, True.intro⟩, step114417⟩, True.intro⟩, step114418⟩, True.intro⟩, step114419⟩, step114420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114421 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step114422 : Forces 17 181 16 [1,3,15,0,14,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step145169 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step145170 : Forces 17 181 17 [1,3,16,15,14,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step145171 : Forces 17 181 17 [1,3,0,15,14,12,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step167749 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167750 : Forces 17 181 18 [1,3,17,15,14,12,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step167751 : Forces 17 181 18 [1,3,0,15,14,12,10,17,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167752 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,16,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167753 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,16,8,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step145172 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167752⟩, step167753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167754 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167755 : Forces 17 181 18 [1,3,17,15,14,12,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step167756 : Forces 17 181 18 [1,3,0,15,14,12,10,17,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167757 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167758 : Forces 17 181 18 [1,3,0,15,14,12,10,0,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 3 6 10 13 41 ?_
  decide +kernel

theorem step145173 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167756⟩, True.intro⟩, step167757⟩, True.intro⟩, True.intro⟩, step167758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145174 : Forces 17 181 17 [1,3,0,15,14,12,10,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114423 : Forces 17 181 16 [1,3,0,15,14,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145171⟩, True.intro⟩, step145172⟩, True.intro⟩, step145173⟩, step145174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145175 : Forces 17 181 17 [1,3,0,0,14,12,10,15,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc52462902d4714a30f34618830c2),(4,p 0x10c283166cc5245a902d4714a30f34618830c2),(12,p 0x861398b3662922d4814a38f34518828c2),(8,p 0x42d98c5992d4914a40b24418820c2),(4,p 0x1b64c62cb94a4891c318818c2),(2,p 0x1b318c14a5091c318818c2)] ?_
  decide +kernel

theorem step145176 : Forces 17 181 17 [1,3,16,0,14,12,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x861418b3262922d4816a38a51878c41862083102),(715,p 0xeb263165ca5242108)] ?_
  decide +kernel

theorem step145177 : Forces 17 181 17 [1,3,0,16,14,12,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(666,p 0x759318b2e52921c318818c2)] ?_
  decide +kernel

theorem step145178 : Forces 17 181 17 [1,3,0,0,14,12,10,15,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step145179 : Forces 17 181 17 [1,3,0,0,14,12,10,15,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step145180 : Forces 17 181 17 [1,3,0,0,14,12,10,15,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114424 : Forces 17 181 16 [1,3,0,0,14,12,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145176⟩, step145177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145178⟩, True.intro⟩, step145179⟩, step145180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145181 : Forces 17 181 17 [1,3,0,0,14,12,10,0,9,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step145182 : Forces 17 181 17 [1,3,16,0,14,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step167759 : Forces 17 181 18 [1,3,0,16,14,12,10,0,9,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167760 : Forces 17 181 18 [1,3,17,16,14,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step167761 : Forces 17 181 18 [1,3,0,16,14,12,10,17,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step175918 : Forces 17 181 19 [1,3,0,16,14,12,10,0,9,15,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175919 : Forces 17 181 19 [1,3,18,16,14,12,10,0,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step175920 : Forces 17 181 19 [1,3,0,16,14,12,10,18,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step175921 : Forces 17 181 19 [1,3,0,16,14,12,10,0,9,15,8,17,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step167762 : Forces 17 181 18 [1,3,0,16,14,12,10,0,9,15,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167763 : Forces 17 181 18 [1,3,0,16,14,12,10,0,9,15,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145183 : Forces 17 181 17 [1,3,0,16,14,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167762⟩, step167763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145184 : Forces 17 181 17 [1,3,0,0,14,12,10,16,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145185 : Forces 17 181 17 [1,3,0,0,14,12,10,0,9,15,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145186 : Forces 17 181 17 [1,3,0,0,14,12,10,0,9,15,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114425 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145182⟩, step145183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145185⟩, step145186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145187 : Forces 17 181 17 [1,3,0,0,14,12,10,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step145188 : Forces 17 181 17 [1,3,16,0,14,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step167764 : Forces 17 181 18 [1,3,0,16,14,12,10,0,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167765 : Forces 17 181 18 [1,3,17,16,14,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step167766 : Forces 17 181 18 [1,3,0,16,14,12,10,17,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167767 : Forces 17 181 18 [1,3,0,16,14,12,10,0,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step167768 : Forces 17 181 18 [1,3,0,16,14,12,10,0,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145189 : Forces 17 181 17 [1,3,0,16,14,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167766⟩, True.intro⟩, step167767⟩, True.intro⟩, True.intro⟩, step167768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145190 : Forces 17 181 17 [1,3,0,0,14,12,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step167769 : Forces 17 181 18 [1,3,0,0,14,12,10,0,9,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step167770 : Forces 17 181 18 [1,3,17,0,14,12,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step175922 : Forces 17 181 19 [1,3,0,17,14,12,10,0,9,16,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175923 : Forces 17 181 19 [1,3,18,17,14,12,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 39 ?_
  decide +kernel

theorem step175924 : Forces 17 181 19 [1,3,0,17,14,12,10,18,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 43 ?_
  decide +kernel

theorem step175925 : Forces 17 181 19 [1,3,0,17,14,12,10,0,9,16,8,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167771 : Forces 17 181 18 [1,3,0,17,14,12,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167772 : Forces 17 181 18 [1,3,0,0,14,12,10,17,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step167773 : Forces 17 181 18 [1,3,0,0,14,12,10,0,9,16,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145191 : Forces 17 181 17 [1,3,0,0,14,12,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167770⟩, step167771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145192 : Forces 17 181 17 [1,3,0,0,14,12,10,0,9,0,8,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114426 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step145187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145188⟩, step145189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145190⟩, True.intro⟩, step145191⟩, True.intro⟩, True.intro⟩, step145192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114427 : Forces 17 181 16 [1,3,0,0,14,12,10,0,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90725 : Forces 17 181 15 [1,3,0,0,14,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114422⟩, step114423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114424⟩, True.intro⟩, step114425⟩, True.intro⟩, step114426⟩, step114427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114428 : Forces 17 181 16 [1,3,0,0,0,12,10,14,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step114429 : Forces 17 181 16 [1,3,15,0,0,12,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step145193 : Forces 17 181 17 [1,3,0,15,0,12,10,14,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step145194 : Forces 17 181 17 [1,3,16,15,0,12,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step145195 : Forces 17 181 17 [1,3,0,15,16,12,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step145196 : Forces 17 181 17 [1,3,0,15,0,12,10,14,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step145197 : Forces 17 181 17 [1,3,0,15,0,12,10,14,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145198 : Forces 17 181 17 [1,3,0,15,0,12,10,14,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114430 : Forces 17 181 16 [1,3,0,15,0,12,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145194⟩, True.intro⟩, step145195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145196⟩, True.intro⟩, step145197⟩, step145198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114431 : Forces 17 181 16 [1,3,0,0,15,12,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 250 [(2,p 0x10c283166cc52462902d4716a31134618830c2),(9,p 0x10c2831664c5245a902d4714a31134618830c2),(7,p 0x10c2831664c5245a902d4714a30f34518828c2),(1,p 0x2164c62cb96a48b24418820c2),(14,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step114432 : Forces 17 181 16 [1,3,0,0,0,12,10,14,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step114433 : Forces 17 181 16 [1,3,0,0,0,12,10,14,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step114434 : Forces 17 181 16 [1,3,0,0,0,12,10,14,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b314916a40b51c528c44f34618830c2),(666,p 0x19318b2e52923491c318818c2)] ?_
  decide +kernel

theorem step90726 : Forces 17 181 15 [1,3,0,0,0,12,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114429⟩, step114430⟩, step114431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114432⟩, True.intro⟩, step114433⟩, step114434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90727 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step90728 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step90729 : Forces 17 181 15 [1,3,0,0,0,12,10,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21398b325a9254941c4a0c3cd24418820c2),(1333,p 0xc98c597294926420e3491c318818c2),(667,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step71719 : Forces 17 181 14 [1,3,0,0,0,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90723⟩, step90724⟩, step90725⟩, True.intro⟩, True.intro⟩, step90726⟩, True.intro⟩, step90727⟩, True.intro⟩, step90728⟩, step90729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53724 : Forces 17 181 13 [1,3,0,0,0,12,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71719
  decide +kernel

theorem step53725 : Forces 17 181 13 [1,3,0,0,0,0,10,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(115,p 0x861418b326292314816a3954d134618830c2),(115,p 0x861418b3262922d4816a39344f2c518828c2),(575,p 0x861398b3262922d4816a39344f2c518828c2),(229,p 0x216cc62cb96a4913cb24418820c2),(115,p 0x1b64c62cb94a48f3491c318818c2),(230,p 0x6d9318b16a50f2c91c318818c2)] ?_
  decide +kernel

theorem step90730 : Forces 17 181 15 [1,3,0,0,0,0,10,0,9,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step90731 : Forces 17 181 15 [1,3,14,0,0,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step114435 : Forces 17 181 16 [1,3,0,14,0,0,10,0,9,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step114436 : Forces 17 181 16 [1,3,15,14,0,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step114437 : Forces 17 181 16 [1,3,0,14,15,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step145199 : Forces 17 181 17 [1,3,0,14,0,15,10,0,9,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step145200 : Forces 17 181 17 [1,3,16,14,0,15,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167774 : Forces 17 181 18 [1,3,0,14,16,15,10,0,9,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167775 : Forces 17 181 18 [1,3,17,14,16,15,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167776 : Forces 17 181 18 [1,3,0,14,16,15,10,17,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58d62863122c518828c2),(1905,p 0xeb263161c318818c2)] ?_
  decide +kernel

theorem step167777 : Forces 17 181 18 [1,3,0,14,16,15,10,0,9,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167778 : Forces 17 181 18 [1,3,0,14,16,15,10,0,9,12,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145201 : Forces 17 181 17 [1,3,0,14,16,15,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167777⟩, step167778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145202 : Forces 17 181 17 [1,3,0,14,0,15,10,16,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step167779 : Forces 17 181 18 [1,3,0,14,0,15,10,0,9,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167780 : Forces 17 181 18 [1,3,17,14,0,15,10,0,9,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step175926 : Forces 17 181 19 [1,3,0,14,17,15,10,0,9,12,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175927 : Forces 17 181 19 [1,3,18,14,17,15,10,0,9,12,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step177529 : Forces 17 181 20 [1,3,0,14,17,15,10,18,9,12,8,16,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177530 : Forces 17 181 20 [1,3,19,14,17,15,10,18,9,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step177531 : Forces 17 181 20 [1,3,0,14,17,15,10,18,9,12,8,16,19,6,5,2] [] Required := by
  refine collision 4 6 12 16 32 ?_
  decide +kernel

theorem step175928 : Forces 17 181 19 [1,3,0,14,17,15,10,18,9,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175929 : Forces 17 181 19 [1,3,0,14,17,15,10,0,9,12,8,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167781 : Forces 17 181 18 [1,3,0,14,17,15,10,0,9,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167782 : Forces 17 181 18 [1,3,0,14,0,15,10,17,9,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step167783 : Forces 17 181 18 [1,3,0,14,0,15,10,0,9,12,8,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step145203 : Forces 17 181 17 [1,3,0,14,0,15,10,0,9,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167780⟩, True.intro⟩, step167781⟩, True.intro⟩, True.intro⟩, step167782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145204 : Forces 17 181 17 [1,3,0,14,0,15,10,0,9,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 11 12 16 29 ?_
  decide +kernel

theorem step114438 : Forces 17 181 16 [1,3,0,14,0,15,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145200⟩, True.intro⟩, step145201⟩, True.intro⟩, True.intro⟩, step145202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145203⟩, step145204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114439 : Forces 17 181 16 [1,3,0,14,0,0,10,15,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c6249a239482c518828c2),(417,p 0x42c98c58c62889a294824418820c2),(417,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114440 : Forces 17 181 16 [1,3,0,14,0,0,10,0,9,12,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0d6106ac6b545cb41c9a239482c518828c2),(1026,p 0x21081a294a1c318818c2),(513,p 0x21081a294a)] ?_
  decide +kernel

theorem step114441 : Forces 17 181 16 [1,3,0,14,0,0,10,0,9,12,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step90732 : Forces 17 181 15 [1,3,0,14,0,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114436⟩, True.intro⟩, step114437⟩, step114438⟩, True.intro⟩, step114439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114440⟩, step114441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114442 : Forces 17 181 16 [1,3,0,0,14,0,10,0,9,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step114443 : Forces 17 181 16 [1,3,15,0,14,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step114444 : Forces 17 181 16 [1,3,0,15,14,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step114445 : Forces 17 181 16 [1,3,0,0,14,15,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 29 ?_
  decide +kernel

theorem step114446 : Forces 17 181 16 [1,3,0,0,14,0,10,15,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10c28316358a18c48c620990628f2c518828c2),(416,p 0x42d98c58c62888e628b24418820c2),(1250,p 0x759318b0e630b1c318818c2)] ?_
  decide +kernel

theorem step114447 : Forces 17 181 16 [1,3,0,0,14,0,10,0,9,12,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(318,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(159,p 0x6b5a21080c63091c318818c2),(635,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step114448 : Forces 17 181 16 [1,3,0,0,14,0,10,0,9,12,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step90733 : Forces 17 181 15 [1,3,0,0,14,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114443⟩, step114444⟩, True.intro⟩, step114445⟩, True.intro⟩, step114446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114447⟩, step114448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114449 : Forces 17 181 16 [1,3,0,0,0,14,10,0,9,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step114450 : Forces 17 181 16 [1,3,15,0,0,14,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step145205 : Forces 17 181 17 [1,3,0,15,0,14,10,0,9,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step145206 : Forces 17 181 17 [1,3,16,15,0,14,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167784 : Forces 17 181 18 [1,3,0,15,16,14,10,0,9,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167785 : Forces 17 181 18 [1,3,17,15,16,14,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167786 : Forces 17 181 18 [1,3,0,15,16,14,10,17,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58d62863122c518828c2),(1905,p 0xeb263161c318818c2)] ?_
  decide +kernel

theorem step167787 : Forces 17 181 18 [1,3,0,15,16,14,10,0,9,12,8,17,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x8506b0835641aa20d499310716830a41442083c718838c2),(784,p 0x39ad26420e1c318818c2),(589,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step167788 : Forces 17 181 18 [1,3,0,15,16,14,10,0,9,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step145207 : Forces 17 181 17 [1,3,0,15,16,14,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167787⟩, step167788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145208 : Forces 17 181 17 [1,3,0,15,0,14,10,16,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b20c50e624631031872a49483c718838c2),(3,p 0x10b66316318a1e294824418820c2),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step145209 : Forces 17 181 17 [1,3,0,15,0,14,10,0,9,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145210 : Forces 17 181 17 [1,3,0,15,0,14,10,0,9,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 11 12 16 29 ?_
  decide +kernel

theorem step114451 : Forces 17 181 16 [1,3,0,15,0,14,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145206⟩, True.intro⟩, step145207⟩, True.intro⟩, True.intro⟩, step145208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145209⟩, step145210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114452 : Forces 17 181 16 [1,3,0,0,15,14,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 29 ?_
  decide +kernel

theorem step114453 : Forces 17 181 16 [1,3,0,0,0,14,10,15,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step114454 : Forces 17 181 16 [1,3,0,0,0,14,10,0,9,12,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(256,p 0x35ad26420e2c91c318818c2),(513,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step114455 : Forces 17 181 16 [1,3,0,0,0,14,10,0,9,12,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step90734 : Forces 17 181 15 [1,3,0,0,0,14,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114450⟩, step114451⟩, step114452⟩, True.intro⟩, True.intro⟩, step114453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114454⟩, step114455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90735 : Forces 17 181 15 [1,3,0,0,0,0,10,14,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90736 : Forces 17 181 15 [1,3,0,0,0,0,10,0,9,12,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141ac20d58e6a8c96839544f34518828c2),(968,p 0x35ad10840d2c91c318818c2),(645,p 0x21081a59218c6),(1290,p 0x6962108)] ?_
  decide +kernel

theorem step90737 : Forces 17 181 15 [1,3,0,0,0,0,10,0,9,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71720 : Forces 17 181 14 [1,3,0,0,0,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90731⟩, step90732⟩, step90733⟩, step90734⟩, True.intro⟩, step90735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90736⟩, step90737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53726 : Forces 17 181 13 [1,3,0,0,0,0,10,0,9,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71720
  decide +kernel

theorem step53727 : Forces 17 181 13 [1,3,0,0,0,0,10,0,9,0,8,12,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x8506b0835664c524b94839344f2c518828c2),(1,p 0x1ad697294912840f2c91c318818c2),(3,p 0x529421081a59218c6),(1,p 0x294a1a59218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step53728 : Forces 17 181 13 [1,3,0,0,0,0,10,0,9,0,8,0,12,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x42831664b524b94839344f2c518828c2),(555,p 0x3663165ca524992838f34b1c318818c2),(1111,p 0x3263165ca524890838f3491c318818c2)] ?_
  decide +kernel

theorem step12049 : Forces 17 181 11 [1,3,0,0,0,0,0,10,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(109,p 0x10c283166cc52462905d54d134618830c2),(383,p 0x10c283166cc52462905d54cf34618830c2),(218,p 0x10c2731664c5245a9055344d2c518828c2),(164,p 0x10b663165cb52452904d134b24418820c2),(110,p 0x10b263165cb52452904cf34b24418820c2),(54,p 0x6d9318b2e529244f3491c318818c2),(110,p 0x6cc63052943cd2c91c318818c2)] ?_
  decide +kernel

theorem step12050 : Forces 17 181 11 [1,3,0,0,0,0,0,0,9,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2279a59218c6)] ?_
  decide +kernel

theorem step12051 : Forces 17 181 11 [1,3,0,0,0,0,0,0,9,0,8,10,0,6,5,2] [] Required := by
  refine priced 10004 [(476,p 0x10a0d6106acd98a4995d54cf34618830c2),(318,p 0x10a0d6106acc98a4975533cf2c518828c2),(158,p 0xb94a4913cf2c91c318818c2),(159,p 0x14a5113cf2c91c318818c2),(159,p 0x14a5113cd2c91c318818c2),(159,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step12052 : Forces 17 181 11 [1,3,0,0,0,0,0,0,9,0,8,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x85062d098a4995d54cf34618830c2),(51,p 0x85062cd98a4975d544f34618830c2),(100,p 0x84f62cc98a4975d344f34518828c2),(244,p 0x84e62cc98a49755344f34518828c2),(99,p 0x84e62cc98a49755344f2c518828c2),(300,p 0x74c62cc96a4954d13cd24418820c2),(191,p 0x64c62cb94a49344f34b24318818c2),(4,p 0x64c62cb94a49344f34b1c318818c2),(4,p 0x64c62cb94a49144f34b1c318818c2),(144,p 0x64c62cb94a49144f3491c318818c2),(78,p 0x318c14a5113cd2c91c318818c2),(27,p 0x6318294a2279a59218c6)] ?_
  decide +kernel

theorem step12053 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,9,8,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062c6b146595d54cf34618830c2),(4,p 0x2185062c6b146575d544f34618830c2),(12,p 0x2184e62c6b1465755344f34518828c2),(8,p 0x216cc62c63145d54d13cb24418820c2),(4,p 0xdb2631655144f3491c318818c2),(2,p 0x3663184d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step12054 : Forces 17 181 11 [1,3,10,0,0,0,0,0,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

end Pure17L181
