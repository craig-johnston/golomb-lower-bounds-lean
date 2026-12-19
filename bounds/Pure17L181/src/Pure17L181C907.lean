import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step52208 : Forces 17 181 13 [1,3,0,8,0,0,10,0,0,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41caa6394834618830c2),(4,p 0x10c283166d95cb41caa2394834618830c2),(12,p 0x10c273166d95ca41c9a2394834518828c2),(8,p 0x10b6631665754941c89e294824418820c2),(4,p 0x36c98c59755121071e314a1c318818c2),(2,p 0x36631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step52209 : Forces 17 181 13 [1,3,12,8,0,0,10,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x861418b36cb25a0e5531ca40c51862883142),(137,p 0x861418b36cae5a0e5511ca40c51862883142),(409,p 0x861398b36cae520e4d11ca40c51852882942),(273,p 0x10b6631665754941c89e2948),(136,p 0x36c98c59755121071e314a),(454,p 0x36631855321081a294a)] ?_
  decide +kernel

theorem step52210 : Forces 17 181 13 [1,3,0,8,12,0,10,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(65,p 0x861418b42db2620e5c931449883c718838c2),(521,p 0x861398b36cae520e4c8314398834518828c2),(261,p 0x861358b32cae520e4c831439882c518828c2),(163,p 0x85b318b32baa4a0e44731439882c518828c2),(32,p 0xc630aa64210)] ?_
  decide +kernel

theorem step52211 : Forces 17 181 13 [1,3,0,8,0,12,10,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(303,p 0x861418b3acae5a0e290622414834618830c2),(152,p 0x861418b36cae520e250622394834618830c2),(757,p 0x85b318b32ba64a0e21061e314824418820c2),(758,p 0xc630aa64210),(303,p 0x4a52)] ?_
  decide +kernel

theorem step87146 : Forces 17 181 15 [1,3,0,8,0,0,10,12,0,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step87147 : Forces 17 181 15 [1,3,14,8,0,0,10,12,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step87148 : Forces 17 181 15 [1,3,0,8,14,0,10,12,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step107029 : Forces 17 181 16 [1,3,0,8,0,14,10,12,0,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step107030 : Forces 17 181 16 [1,3,15,8,0,14,10,12,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a4294a)] ?_
  decide +kernel

theorem step107031 : Forces 17 181 16 [1,3,0,8,15,14,10,12,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10007 [(50,p 0x10c2831685b312816938b4984a4a3c718838c2),(214,p 0x10c283166d9312816938a4984a4a3c618830c2),(66,p 0x10c283166d9312816938a4984a4a34618830c2),(124,p 0x861418b36c96940b49c4a4c34618830c2),(157,p 0x861418b36c96940b49c4a4c34518828c2),(33,p 0x42d9ac5995cb4a04a4e2c518828c2),(297,p 0x42d98c5995ca4a04a4e24418820c2),(181,p 0x1b318c2e4a521c318818c2)] ?_
  decide +kernel

theorem step107032 : Forces 17 181 16 [1,3,0,8,0,14,10,12,15,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(794,p 0x10c2731664c5245a9029472239482c518828c2),(317,p 0x85b318b325a9229481e314824418820c2),(79,p 0x42c98c59729491a294824418820c2),(80,p 0x3ac98c59729491a294824418820c2),(476,p 0xc6305294)] ?_
  decide +kernel

theorem step107033 : Forces 17 181 16 [1,3,0,8,0,14,10,12,0,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step107034 : Forces 17 181 16 [1,3,0,8,0,14,10,12,0,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step107035 : Forces 17 181 16 [1,3,0,8,0,14,10,12,0,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59b64b4a0524e25262239482c518828c2),(785,p 0x6cc62cbaa4a5025271e314824418820c2),(196,p 0x94a4294a)] ?_
  decide +kernel

theorem step87149 : Forces 17 181 15 [1,3,0,8,0,14,10,12,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107030⟩, True.intro⟩, step107031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107032⟩, step107033⟩, True.intro⟩, step107034⟩, step107035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87150 : Forces 17 181 15 [1,3,0,8,0,0,10,12,14,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc599314916a40a51c9a239482c518828c2),(666,p 0x216cc62cc96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step107036 : Forces 17 181 16 [1,3,0,8,0,0,10,12,0,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step107037 : Forces 17 181 16 [1,3,15,8,0,0,10,12,0,14,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step107038 : Forces 17 181 16 [1,3,0,8,15,0,10,12,0,14,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step134951 : Forces 17 181 17 [1,3,0,8,0,15,10,12,0,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step134952 : Forces 17 181 17 [1,3,16,8,0,15,10,12,0,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step134953 : Forces 17 181 17 [1,3,0,8,16,15,10,12,0,14,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x430a0c58d628c96940b49c524c34618830c2),(555,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step134954 : Forces 17 181 17 [1,3,0,8,0,15,10,12,16,14,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x2184e62c631431892239482c518828c2),(666,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step134955 : Forces 17 181 17 [1,3,0,8,0,15,10,12,0,14,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step134956 : Forces 17 181 17 [1,3,0,8,0,15,10,12,0,14,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step107039 : Forces 17 181 16 [1,3,0,8,0,15,10,12,0,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134952⟩, True.intro⟩, step134953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134954⟩, True.intro⟩, True.intro⟩, step134955⟩, step134956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107040 : Forces 17 181 16 [1,3,0,8,0,0,10,12,15,14,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(877,p 0x861398b18c50c6249a239482c518828c2),(176,p 0x42d98c58c62889a314824418820c2),(175,p 0x1d64c62c79a294824418820c2),(176,p 0xc630318c)] ?_
  decide +kernel

theorem step107041 : Forces 17 181 16 [1,3,0,8,0,0,10,12,0,14,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(83,p 0x2141ac20d58d6a8c96940b49c9a2414834618830c2),(84,p 0x10a0d60f6acc96940a49c9a239482c518828c2),(750,p 0x10a0d60e6acc96940a49c9a239482c518828c2),(250,p 0x735a5494a0796294824418820c2)] ?_
  decide +kernel

theorem step107042 : Forces 17 181 16 [1,3,0,8,0,0,10,12,0,14,9,0,15,6,5,2] [] Required := by
  refine priced 10003 [(179,p 0x10a0c58d628c96940b49c9a239482c518828c2),(416,p 0x109cc58c628b96940a49c9a239482c518828c2),(119,p 0x109ac58c628b94940949c89e39482c518828c2),(596,p 0xe98c58c628b94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step87151 : Forces 17 181 15 [1,3,0,8,0,0,10,12,0,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107037⟩, True.intro⟩, step107038⟩, step107039⟩, True.intro⟩, True.intro⟩, step107040⟩, True.intro⟩, True.intro⟩, step107041⟩, step107042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87152 : Forces 17 181 15 [1,3,0,8,0,0,10,12,0,0,9,14,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x4283583dab32c96940a49c9a239482c518828c2),(2,p 0x42835839ab32c96940a49c9a239482c518828c2),(1,p 0x1cd6975494a079a294824418820c2),(3,p 0xa528318c)] ?_
  decide +kernel

theorem step87153 : Forces 17 181 15 [1,3,0,8,0,0,10,12,0,0,9,0,14,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x21418b36c96940b49c9a2414834518828c2),(1,p 0x1b318b2eb92940949c89a314824418820c2)] ?_
  decide +kernel

theorem step71272 : Forces 17 181 14 [1,3,0,8,0,0,10,12,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87147⟩, True.intro⟩, step87148⟩, step87149⟩, True.intro⟩, True.intro⟩, step87150⟩, step87151⟩, True.intro⟩, step87152⟩, step87153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52212 : Forces 17 181 13 [1,3,0,8,0,0,10,12,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71272
  decide +kernel

theorem step87154 : Forces 17 181 15 [1,3,0,8,0,0,10,0,12,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step87155 : Forces 17 181 15 [1,3,14,8,0,0,10,0,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c5a1314932620e5d524a41051872883942),(46,p 0x430a0c5a1314932620e55320a40e51862883142),(2,p 0x430a0c59f3149325a0e55320a40e51862883142),(78,p 0x430a0c59b31492e5a0e5511ca40c51862883142),(321,p 0x430a0c59931492e520e4d11ca40c51852882942),(379,p 0x10be631664b524a9283913c62902946),(81,p 0x85b318b325a9254941c89e2948),(308,p 0x859318b2e5a9254841c79e2948),(14,p 0x1b318c14a51121071e314a),(29,p 0x6cc630529421081a294a),(754,p 0xc630529421081a294a),(224,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step87156 : Forces 17 181 15 [1,3,0,8,14,0,10,0,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc59931492e520e4c831439882c518828c2),(278,p 0x42e98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step107043 : Forces 17 181 16 [1,3,0,8,0,14,10,0,12,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107044 : Forces 17 181 16 [1,3,15,8,0,14,10,0,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step107045 : Forces 17 181 16 [1,3,0,8,15,14,10,0,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(256,p 0x2185062cd98a4972d07128308414420834618830c2),(513,p 0x10c2731664c524b948389418420a2c518828c2),(257,p 0x85d318b325a9254941c420c2c518828c2),(256,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step107046 : Forces 17 181 16 [1,3,0,8,0,14,10,15,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(794,p 0x10c2731664c5245a9029472239482c518828c2),(317,p 0x85b318b325a9229481e314824418820c2),(79,p 0x42c98c59729491a294824418820c2),(80,p 0x3ac98c59729491a294824418820c2),(476,p 0xc6305294)] ?_
  decide +kernel

theorem step107047 : Forces 17 181 16 [1,3,0,8,0,14,10,0,12,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step107048 : Forces 17 181 16 [1,3,0,8,0,14,10,0,12,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step107049 : Forces 17 181 16 [1,3,0,8,0,14,10,0,12,0,9,0,15,6,5,2] [] Required := by
  refine priced 4998 [(339,p 0x10a0c59b31492e5a0e290622394834618830c2),(28,p 0x10a0c59b31492e520e25061e39482c518828c2),(113,p 0x64c62cb94a49321071a294824418820c2)] ?_
  decide +kernel

theorem step87157 : Forces 17 181 15 [1,3,0,8,0,14,10,0,12,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107044⟩, True.intro⟩, step107045⟩, True.intro⟩, True.intro⟩, step107046⟩, True.intro⟩, step107047⟩, True.intro⟩, step107048⟩, step107049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87158 : Forces 17 181 15 [1,3,0,8,0,0,10,14,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc599314916a40a51c9a239482c518828c2),(666,p 0x216cc62cc96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step87159 : Forces 17 181 15 [1,3,0,8,0,0,10,0,12,14,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(800,p 0x4309cc58c62863125ca41c99e39482c518828c2),(133,p 0x216cc62c631454941c89e31482c518828c2),(267,p 0x216cc62c631454941c89e314824418820c2),(400,p 0x631821081a294a)] ?_
  decide +kernel

theorem step87160 : Forces 17 181 15 [1,3,0,8,0,0,10,0,12,0,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(980,p 0x42835839ab3262925ca41c99e39482c518828c2),(196,p 0x35ad2e52924c841c79a294824418820c2),(589,p 0x14a508420318c)] ?_
  decide +kernel

theorem step87161 : Forces 17 181 15 [1,3,0,8,0,0,10,0,12,0,9,0,14,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x21418b3662925cb41c9a239482c518828c2),(785,p 0x1b318b2e5a924c941c79a294824418820c2),(392,p 0x14a508420318c)] ?_
  decide +kernel

theorem step71273 : Forces 17 181 14 [1,3,0,8,0,0,10,0,12,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87155⟩, True.intro⟩, step87156⟩, step87157⟩, True.intro⟩, step87158⟩, True.intro⟩, step87159⟩, True.intro⟩, step87160⟩, step87161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52213 : Forces 17 181 13 [1,3,0,8,0,0,10,0,12,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71273
  decide +kernel

theorem step87162 : Forces 17 181 15 [1,3,0,8,0,0,10,0,0,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step87163 : Forces 17 181 15 [1,3,14,8,0,0,10,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c590628cb2620e5d524a41051872883942),(46,p 0x430a0c590628cb2620e55320a40e51862883142),(2,p 0x430a0c58f628cb25a0e55320a40e51862883142),(78,p 0x430a0c58d628cae5a0e5511ca40c51862883142),(321,p 0x430a0c58c628cae520e4d11ca40c51852882942),(379,p 0x10be6316318a2ea9283913c62902946),(81,p 0x85b318b18c51754941c89e2948),(308,p 0x42c98c59754841c79e2948),(14,p 0x3663184d121071e314a),(29,p 0xd98c61321081a294a),(754,p 0x18c61321081a294a),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step87164 : Forces 17 181 15 [1,3,0,8,14,0,10,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(351,p 0x430a0c58e628cae5a0e4c8314418834618830c2),(351,p 0x4309cc58c628cae520e44731439882c518828c2),(263,p 0x42e98c58c628baa4a0e44731431882c518828c2),(263,p 0xc630990840631818c6),(1140,p 0x4c8420318c)] ?_
  decide +kernel

theorem step107050 : Forces 17 181 16 [1,3,0,8,0,14,10,0,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step107051 : Forces 17 181 16 [1,3,15,8,0,14,10,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420294a)] ?_
  decide +kernel

theorem step107052 : Forces 17 181 16 [1,3,0,8,15,14,10,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 5001 [(345,p 0x2185062c6b146572d07128308414420834618830c2),(86,p 0x85d318b18c51754941c420c2c518828c2),(86,p 0x63184c842018c6),(259,p 0x264210)] ?_
  decide +kernel

theorem step134957 : Forces 17 181 17 [1,3,0,8,0,14,10,15,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step134958 : Forces 17 181 17 [1,3,16,8,0,14,10,15,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step134959 : Forces 17 181 17 [1,3,0,8,16,14,10,15,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step159654 : Forces 17 181 18 [1,3,0,8,0,14,10,15,16,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step159655 : Forces 17 181 18 [1,3,17,8,0,14,10,15,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159656 : Forces 17 181 18 [1,3,0,8,17,14,10,15,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step173068 : Forces 17 181 19 [1,3,0,8,0,14,10,15,16,12,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173069 : Forces 17 181 19 [1,3,18,8,0,14,10,15,16,12,9,17,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step173070 : Forces 17 181 19 [1,3,0,8,18,14,10,15,16,12,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step173071 : Forces 17 181 19 [1,3,0,8,0,14,10,15,16,12,9,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step159657 : Forces 17 181 18 [1,3,0,8,0,14,10,15,16,12,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173069⟩, True.intro⟩, step173070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159658 : Forces 17 181 18 [1,3,0,8,0,14,10,15,16,12,9,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step134960 : Forces 17 181 17 [1,3,0,8,0,14,10,15,16,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159655⟩, True.intro⟩, step159656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159657⟩, step159658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134961 : Forces 17 181 17 [1,3,0,8,0,14,10,15,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step134962 : Forces 17 181 17 [1,3,0,8,0,14,10,15,0,12,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x85062c731464b4a05a4e292622414834618830c2),(833,p 0x3a6316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step107053 : Forces 17 181 16 [1,3,0,8,0,14,10,15,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134958⟩, True.intro⟩, step134959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134960⟩, True.intro⟩, True.intro⟩, step134961⟩, step134962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134963 : Forces 17 181 17 [1,3,0,8,0,14,10,0,15,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step134964 : Forces 17 181 17 [1,3,16,8,0,14,10,0,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step134965 : Forces 17 181 17 [1,3,0,8,16,14,10,0,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step159659 : Forces 17 181 18 [1,3,0,8,0,14,10,16,15,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step159660 : Forces 17 181 18 [1,3,17,8,0,14,10,16,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159661 : Forces 17 181 18 [1,3,0,8,17,14,10,16,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step159662 : Forces 17 181 18 [1,3,0,8,0,14,10,16,15,12,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step159663 : Forces 17 181 18 [1,3,0,8,0,14,10,16,15,12,9,0,17,6,5,2] [] Required := by
  refine priced 10002 [(357,p 0x85062c6b14318922394834518828c2),(1072,p 0x3a6316318a1e314824418820c2)] ?_
  decide +kernel

theorem step134966 : Forces 17 181 17 [1,3,0,8,0,14,10,16,15,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159660⟩, True.intro⟩, step159661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159662⟩, step159663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159664 : Forces 17 181 18 [1,3,0,8,0,14,10,0,15,12,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step159665 : Forces 17 181 18 [1,3,17,8,0,14,10,0,15,12,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step159666 : Forces 17 181 18 [1,3,0,8,17,14,10,0,15,12,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step159667 : Forces 17 181 18 [1,3,0,8,0,14,10,17,15,12,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step159668 : Forces 17 181 18 [1,3,0,8,0,14,10,0,15,12,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step134967 : Forces 17 181 17 [1,3,0,8,0,14,10,0,15,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step159664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159665⟩, True.intro⟩, step159666⟩, True.intro⟩, True.intro⟩, step159667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134968 : Forces 17 181 17 [1,3,0,8,0,14,10,0,15,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step107054 : Forces 17 181 16 [1,3,0,8,0,14,10,0,15,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134964⟩, True.intro⟩, step134965⟩, True.intro⟩, True.intro⟩, step134966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134967⟩, step134968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107055 : Forces 17 181 16 [1,3,0,8,0,14,10,0,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step107056 : Forces 17 181 16 [1,3,0,8,0,14,10,0,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step87165 : Forces 17 181 15 [1,3,0,8,0,14,10,0,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107051⟩, True.intro⟩, step107052⟩, True.intro⟩, True.intro⟩, step107053⟩, step107054⟩, True.intro⟩, True.intro⟩, step107055⟩, step107056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107057 : Forces 17 181 16 [1,3,0,8,0,0,10,14,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step107058 : Forces 17 181 16 [1,3,15,8,0,0,10,14,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step107059 : Forces 17 181 16 [1,3,0,8,15,0,10,14,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(252,p 0x2185062c6b1464b4a05a4e4c8314418834618830c2),(503,p 0x2184e62c631464b4a0524e4c831439882c518828c2),(126,p 0x2174c62c63145ca4a04a4e44731431882c518828c2),(188,p 0x216cc62c63145ca4a04a4e44731431882c418820c2),(315,p 0x18c6094a4318c)] ?_
  decide +kernel

theorem step134969 : Forces 17 181 17 [1,3,0,8,0,15,10,14,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step134970 : Forces 17 181 17 [1,3,16,8,0,15,10,14,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step134971 : Forces 17 181 17 [1,3,0,8,16,15,10,14,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step159669 : Forces 17 181 18 [1,3,0,8,0,15,10,14,16,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step159670 : Forces 17 181 18 [1,3,17,8,0,15,10,14,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159671 : Forces 17 181 18 [1,3,0,8,17,15,10,14,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 42 ?_
  decide +kernel

theorem step173072 : Forces 17 181 19 [1,3,0,8,0,15,10,14,16,12,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173073 : Forces 17 181 19 [1,3,18,8,0,15,10,14,16,12,9,17,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step173074 : Forces 17 181 19 [1,3,0,8,18,15,10,14,16,12,9,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step173075 : Forces 17 181 19 [1,3,0,8,0,15,10,14,16,12,9,17,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step159672 : Forces 17 181 18 [1,3,0,8,0,15,10,14,16,12,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173073⟩, True.intro⟩, step173074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159673 : Forces 17 181 18 [1,3,0,8,0,15,10,14,16,12,9,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step134972 : Forces 17 181 17 [1,3,0,8,0,15,10,14,16,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159670⟩, True.intro⟩, step159671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159672⟩, step159673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134973 : Forces 17 181 17 [1,3,0,8,0,15,10,14,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step134974 : Forces 17 181 17 [1,3,0,8,0,15,10,14,0,12,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x85062c731464b4a05a4e292622414834618830c2),(833,p 0x3a6316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step107060 : Forces 17 181 16 [1,3,0,8,0,15,10,14,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134970⟩, True.intro⟩, step134971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134972⟩, True.intro⟩, True.intro⟩, step134973⟩, step134974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134975 : Forces 17 181 17 [1,3,0,8,0,0,10,14,15,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620aa6394834618830c2),(4,p 0x861418b1ac50c624aa2394834618830c2),(12,p 0x861398b1ac50c6249a2394834518828c2),(8,p 0x42d98c58c62889e294824418820c2),(4,p 0x6d9318b1e314a1c318818c2),(2,p 0x1b318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step134976 : Forces 17 181 17 [1,3,16,8,0,0,10,14,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step134977 : Forces 17 181 17 [1,3,0,8,16,0,10,14,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step159674 : Forces 17 181 18 [1,3,0,8,0,16,10,14,15,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step159675 : Forces 17 181 18 [1,3,17,8,0,16,10,14,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159676 : Forces 17 181 18 [1,3,0,8,17,16,10,14,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 41 ?_
  decide +kernel

theorem step159677 : Forces 17 181 18 [1,3,0,8,0,16,10,14,15,12,9,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step159678 : Forces 17 181 18 [1,3,0,8,0,16,10,14,15,12,9,0,17,6,5,2] [] Required := by
  refine priced 10002 [(357,p 0x85062c6b14318922394834518828c2),(1072,p 0x3a6316318a1e314824418820c2)] ?_
  decide +kernel

theorem step134978 : Forces 17 181 17 [1,3,0,8,0,16,10,14,15,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159675⟩, True.intro⟩, step159676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159677⟩, step159678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134979 : Forces 17 181 17 [1,3,0,8,0,0,10,14,15,12,9,16,0,6,5,2] [] Required := by
  refine priced 9997 [(952,p 0x10a0d60e6ac99e39482c518828c2),(238,p 0xe6b4796294824418820c2),(953,p 0x1a294a)] ?_
  decide +kernel

theorem step134980 : Forces 17 181 17 [1,3,0,8,0,0,10,14,15,12,9,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step107061 : Forces 17 181 16 [1,3,0,8,0,0,10,14,15,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134976⟩, True.intro⟩, step134977⟩, step134978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134979⟩, step134980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107062 : Forces 17 181 16 [1,3,0,8,0,0,10,14,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step107063 : Forces 17 181 16 [1,3,0,8,0,0,10,14,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step87166 : Forces 17 181 15 [1,3,0,8,0,0,10,14,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107058⟩, True.intro⟩, step107059⟩, step107060⟩, True.intro⟩, True.intro⟩, step107061⟩, True.intro⟩, True.intro⟩, step107062⟩, step107063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107064 : Forces 17 181 16 [1,3,0,8,0,0,10,0,14,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step107065 : Forces 17 181 16 [1,3,15,8,0,0,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 26 ?_
  decide +kernel

theorem step134981 : Forces 17 181 17 [1,3,0,8,15,0,10,0,14,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step134982 : Forces 17 181 17 [1,3,16,8,15,0,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x10c28316418a18c49931072e518a24c41061873083982),(46,p 0x10c28316418a18c49931072a498a20c40e61863083182),(2,p 0x10c283163d8a18c4992d072a498a20c40e61863083182),(78,p 0x10c28316358a18c4972d072a418a1cc40c61863083182),(321,p 0x430a0c58c62863125ca41c99062873103186),(379,p 0x10be6316318a2a4a0e4473143188),(81,p 0x85b318b18c515250722398a),(308,p 0x42c98c59521071e398a),(14,p 0xd98c61121071e318a),(29,p 0xd98c608420318c),(978,p 0x18c608420318c)] ?_
  decide +kernel

theorem step134983 : Forces 17 181 17 [1,3,0,8,15,16,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step134984 : Forces 17 181 17 [1,3,0,8,15,0,10,16,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step134985 : Forces 17 181 17 [1,3,0,8,15,0,10,0,14,12,9,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e44731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step134986 : Forces 17 181 17 [1,3,0,8,15,0,10,0,14,12,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x85062c6b1431892e5a0e4c8314398834618830c2),(185,p 0xc98c59321071e318a24418820c2)] ?_
  decide +kernel

theorem step107066 : Forces 17 181 16 [1,3,0,8,15,0,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134982⟩, True.intro⟩, True.intro⟩, step134983⟩, True.intro⟩, step134984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134985⟩, step134986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134987 : Forces 17 181 17 [1,3,0,8,0,15,10,0,14,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step134988 : Forces 17 181 17 [1,3,16,8,0,15,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step159679 : Forces 17 181 18 [1,3,0,8,16,15,10,0,14,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step159680 : Forces 17 181 18 [1,3,17,8,16,15,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159681 : Forces 17 181 18 [1,3,0,8,16,15,10,17,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step159682 : Forces 17 181 18 [1,3,0,8,16,15,10,0,14,12,9,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step159683 : Forces 17 181 18 [1,3,0,8,16,15,10,0,14,12,9,0,17,6,5,2] [] Required := by
  refine priced 10002 [(625,p 0x21418b1cc50c624b948389418420a34618830c2),(417,p 0x1b318b26420e24418820c2)] ?_
  decide +kernel

theorem step134989 : Forces 17 181 17 [1,3,0,8,16,15,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159682⟩, step159683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134990 : Forces 17 181 17 [1,3,0,8,0,15,10,16,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step134991 : Forces 17 181 17 [1,3,0,8,0,15,10,0,14,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step134992 : Forces 17 181 17 [1,3,0,8,0,15,10,0,14,12,9,0,16,6,5,2] [] Required := by
  refine priced 5001 [(303,p 0x85062c731431892e520e25061e39482c518828c2),(379,p 0xc98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step107067 : Forces 17 181 16 [1,3,0,8,0,15,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step134987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134988⟩, True.intro⟩, step134989⟩, True.intro⟩, True.intro⟩, step134990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134991⟩, step134992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107068 : Forces 17 181 16 [1,3,0,8,0,0,10,15,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x861398b18c50c62499e39482c518828c2),(666,p 0x42d98c58c62889e314824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step107069 : Forces 17 181 16 [1,3,0,8,0,0,10,0,14,12,9,15,0,6,5,2] [] Required := by
  refine priced 9997 [(952,p 0x8506b073565ca41c99e39482c518828c2),(238,p 0x735a4c841c79a294824418820c2),(715,p 0x21081a294a)] ?_
  decide +kernel

theorem step107070 : Forces 17 181 16 [1,3,0,8,0,0,10,0,14,12,9,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step87167 : Forces 17 181 15 [1,3,0,8,0,0,10,0,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107065⟩, True.intro⟩, step107066⟩, step107067⟩, True.intro⟩, step107068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107069⟩, step107070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107071 : Forces 17 181 16 [1,3,0,8,0,0,10,0,0,12,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step107072 : Forces 17 181 16 [1,3,15,8,0,0,10,0,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step107073 : Forces 17 181 16 [1,3,0,8,15,0,10,0,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step134993 : Forces 17 181 17 [1,3,0,8,0,15,10,0,0,12,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step134994 : Forces 17 181 17 [1,3,16,8,0,15,10,0,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step134995 : Forces 17 181 17 [1,3,0,8,16,15,10,0,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac1ad59754941c420c2c518828c2),(3,p 0x264210)] ?_
  decide +kernel

theorem step159684 : Forces 17 181 18 [1,3,0,8,0,15,10,16,0,12,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159685 : Forces 17 181 18 [1,3,17,8,0,15,10,16,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159686 : Forces 17 181 18 [1,3,0,8,17,15,10,16,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step173076 : Forces 17 181 19 [1,3,0,8,0,15,10,16,17,12,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173077 : Forces 17 181 19 [1,3,18,8,0,15,10,16,17,12,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173078 : Forces 17 181 19 [1,3,0,8,18,15,10,16,17,12,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 33 ?_
  decide +kernel

theorem step173079 : Forces 17 181 19 [1,3,0,8,0,15,10,16,17,12,9,14,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step159687 : Forces 17 181 18 [1,3,0,8,0,15,10,16,17,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173077⟩, True.intro⟩, step173078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159688 : Forces 17 181 18 [1,3,0,8,0,15,10,16,0,12,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step134996 : Forces 17 181 17 [1,3,0,8,0,15,10,16,0,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step159684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159685⟩, True.intro⟩, step159686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159689 : Forces 17 181 18 [1,3,0,8,0,15,10,0,16,12,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step159690 : Forces 17 181 18 [1,3,17,8,0,15,10,0,16,12,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159691 : Forces 17 181 18 [1,3,0,8,17,15,10,0,16,12,9,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step173080 : Forces 17 181 19 [1,3,0,8,0,15,10,17,16,12,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173081 : Forces 17 181 19 [1,3,18,8,0,15,10,17,16,12,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173082 : Forces 17 181 19 [1,3,0,8,18,15,10,17,16,12,9,14,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step173083 : Forces 17 181 19 [1,3,0,8,0,15,10,17,16,12,9,14,18,6,5,2] [] Required := by
  refine collision 7 10 11 16 45 ?_
  decide +kernel

theorem step159692 : Forces 17 181 18 [1,3,0,8,0,15,10,17,16,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173081⟩, True.intro⟩, step173082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159693 : Forces 17 181 18 [1,3,0,8,0,15,10,0,16,12,9,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step134997 : Forces 17 181 17 [1,3,0,8,0,15,10,0,16,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step159689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159690⟩, True.intro⟩, step159691⟩, True.intro⟩, True.intro⟩, step159692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134998 : Forces 17 181 17 [1,3,0,8,0,15,10,0,0,12,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step107074 : Forces 17 181 16 [1,3,0,8,0,15,10,0,0,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step134993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134994⟩, True.intro⟩, step134995⟩, True.intro⟩, True.intro⟩, step134996⟩, step134997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134999 : Forces 17 181 17 [1,3,0,8,0,0,10,15,0,12,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step135000 : Forces 17 181 17 [1,3,16,8,0,0,10,15,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a25291a294a)] ?_
  decide +kernel

theorem step135001 : Forces 17 181 17 [1,3,0,8,16,0,10,15,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 9995 [(526,p 0x10a0d6106ac735464c4a05a4e4c8314418834618830c2),(263,p 0x8506b0735664b4a0524e44731439882c518828c2),(1316,p 0x12948631818c6)] ?_
  decide +kernel

theorem step159694 : Forces 17 181 18 [1,3,0,8,0,16,10,15,0,12,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159695 : Forces 17 181 18 [1,3,17,8,0,16,10,15,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step159696 : Forces 17 181 18 [1,3,0,8,17,16,10,15,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step173084 : Forces 17 181 19 [1,3,0,8,0,16,10,15,17,12,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173085 : Forces 17 181 19 [1,3,18,8,0,16,10,15,17,12,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173086 : Forces 17 181 19 [1,3,0,8,18,16,10,15,17,12,9,14,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 52 ?_
  decide +kernel

theorem step173087 : Forces 17 181 19 [1,3,0,8,0,16,10,15,17,12,9,14,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step159697 : Forces 17 181 18 [1,3,0,8,0,16,10,15,17,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173085⟩, True.intro⟩, step173086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159698 : Forces 17 181 18 [1,3,0,8,0,16,10,15,0,12,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step135002 : Forces 17 181 17 [1,3,0,8,0,16,10,15,0,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step159694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159695⟩, True.intro⟩, step159696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135003 : Forces 17 181 17 [1,3,0,8,0,0,10,15,16,12,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(952,p 0x10a0d60e6ac99e39482c518828c2),(238,p 0xe6b4796294824418820c2),(953,p 0x1a294a)] ?_
  decide +kernel

theorem step135004 : Forces 17 181 17 [1,3,0,8,0,0,10,15,0,12,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step107075 : Forces 17 181 16 [1,3,0,8,0,0,10,15,0,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step134999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135000⟩, True.intro⟩, step135001⟩, step135002⟩, True.intro⟩, True.intro⟩, step135003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107076 : Forces 17 181 16 [1,3,0,8,0,0,10,0,15,12,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(952,p 0x8506b073565ca41c99e39482c518828c2),(238,p 0x735a4c841c79a294824418820c2),(715,p 0x21081a294a)] ?_
  decide +kernel

theorem step107077 : Forces 17 181 16 [1,3,0,8,0,0,10,0,0,12,9,14,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step87168 : Forces 17 181 15 [1,3,0,8,0,0,10,0,0,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step107071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107072⟩, True.intro⟩, step107073⟩, step107074⟩, True.intro⟩, step107075⟩, step107076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87169 : Forces 17 181 15 [1,3,0,8,0,0,10,0,0,12,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x21358b18c51754a41c89e39482c418820c2),(370,p 0xd98c5954c841c79a294824418820c2),(1112,p 0x1321081a294a)] ?_
  decide +kernel

theorem step71274 : Forces 17 181 14 [1,3,0,8,0,0,10,0,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87163⟩, True.intro⟩, step87164⟩, step87165⟩, True.intro⟩, step87166⟩, step87167⟩, True.intro⟩, True.intro⟩, step87168⟩, step87169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52214 : Forces 17 181 13 [1,3,0,8,0,0,10,0,0,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71274
  decide +kernel

theorem step52215 : Forces 17 181 13 [1,3,0,8,0,0,10,0,0,0,9,12,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x8506b083566d95ca41c9a2394834518828c2),(517,p 0x735a5d54c841c79a294824418820c2),(862,p 0x55321081a294a),(690,p 0x154c8420318c)] ?_
  decide +kernel

theorem step52216 : Forces 17 181 13 [1,3,0,8,0,0,10,0,0,0,9,0,12,6,5,2] [] Required := by
  refine priced 10002 [(357,p 0x4283166d95ca41c9a239482c518828c2),(357,p 0x426b1665754941c89e39482c418820c2),(357,p 0x3a63165d74c941c89e314824418820c2),(358,p 0x3663165d74c841c79a294824418820c2),(1071,p 0x55321081a294a)] ?_
  decide +kernel

theorem step28680 : Forces 17 181 12 [1,3,0,8,0,0,10,0,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52209⟩, True.intro⟩, step52210⟩, step52211⟩, True.intro⟩, step52212⟩, step52213⟩, step52214⟩, True.intro⟩, step52215⟩, step52216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11587 : Forces 17 181 11 [1,3,0,8,0,0,10,0,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28680
  decide +kernel

theorem step11588 : Forces 17 181 11 [1,3,0,8,0,0,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x10c283166d931282e9a2414834618830c2),(555,p 0x10b6631665729282689a314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step11589 : Forces 17 181 11 [1,3,0,8,0,0,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(88,p 0x10c27b1664c524baa9a2394834618830c2),(701,p 0x10c2731664c524baa99e39482c518828c2),(351,p 0x10b6631664b524aa689e314824418820c2),(88,p 0xfb263165cb5249a279a314824418820c2),(439,p 0x6318294a2279a294a),(438,p 0x318c)] ?_
  decide +kernel

end Pure17L181
