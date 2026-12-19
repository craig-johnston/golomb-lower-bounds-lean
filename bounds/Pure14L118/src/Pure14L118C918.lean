import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40266 : Forces 14 118 11 [1,6,0,8,0,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40267 : Forces 14 118 11 [1,6,10,8,0,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40c51852882942),(834,p 0xdaa52924c941c7962948)] ?_
  decide +kernel

theorem step77159 : Forces 14 118 12 [1,6,0,8,10,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77160 : Forces 14 118 12 [1,6,11,8,10,0,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step125099 : Forces 14 118 13 [1,6,0,8,10,11,9,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125100 : Forces 14 118 13 [1,6,12,8,10,11,9,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step125101 : Forces 14 118 13 [1,6,0,8,10,11,9,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125102 : Forces 14 118 13 [1,6,0,8,10,11,9,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step156872 : Forces 14 118 14 [1,6,0,8,10,11,9,0,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156873 : Forces 14 118 14 [1,6,13,8,10,11,9,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step156874 : Forces 14 118 14 [1,6,0,8,10,11,9,13,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step156875 : Forces 14 118 14 [1,6,0,8,10,11,9,0,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125103 : Forces 14 118 13 [1,6,0,8,10,11,9,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step156872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156874⟩, True.intro⟩, step156875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77161 : Forces 14 118 12 [1,6,0,8,10,11,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125101⟩, True.intro⟩, step125102⟩, step125103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125104 : Forces 14 118 13 [1,6,0,8,10,0,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125105 : Forces 14 118 13 [1,6,12,8,10,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step156876 : Forces 14 118 14 [1,6,0,8,10,12,9,11,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step156877 : Forces 14 118 14 [1,6,13,8,10,12,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step156878 : Forces 14 118 14 [1,6,0,8,10,12,9,11,4,13,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a46ad034618830c2),(2,p 0xd9ab50d5a462d034518828c2),(2,p 0x6ad624318818c2)] ?_
  decide +kernel

theorem step156879 : Forces 14 118 14 [1,6,0,8,10,12,9,11,4,0,13,3,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step125106 : Forces 14 118 13 [1,6,0,8,10,12,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156878⟩, step156879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125107 : Forces 14 118 13 [1,6,0,8,10,0,9,11,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125108 : Forces 14 118 13 [1,6,0,8,10,0,9,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77162 : Forces 14 118 12 [1,6,0,8,10,0,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125105⟩, True.intro⟩, True.intro⟩, step125106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125107⟩, step125108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77163 : Forces 14 118 12 [1,6,0,8,10,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step125109 : Forces 14 118 13 [1,6,0,8,10,0,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125110 : Forces 14 118 13 [1,6,12,8,10,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156880 : Forces 14 118 14 [1,6,0,8,10,12,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156881 : Forces 14 118 14 [1,6,13,8,10,12,9,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step156882 : Forces 14 118 14 [1,6,0,8,10,12,9,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step156883 : Forces 14 118 14 [1,6,0,8,10,12,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step125111 : Forces 14 118 13 [1,6,0,8,10,12,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156882⟩, True.intro⟩, step156883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125112 : Forces 14 118 13 [1,6,0,8,10,0,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125113 : Forces 14 118 13 [1,6,0,8,10,0,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77164 : Forces 14 118 12 [1,6,0,8,10,0,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125110⟩, True.intro⟩, True.intro⟩, step125111⟩, True.intro⟩, step125112⟩, True.intro⟩, step125113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40268 : Forces 14 118 11 [1,6,0,8,10,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77160⟩, True.intro⟩, True.intro⟩, step77161⟩, True.intro⟩, step77162⟩, True.intro⟩, step77163⟩, step77164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77165 : Forces 14 118 12 [1,6,0,8,0,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77166 : Forces 14 118 12 [1,6,11,8,0,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step77167 : Forces 14 118 12 [1,6,0,8,11,10,9,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step125114 : Forces 14 118 13 [1,6,0,8,0,10,9,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125115 : Forces 14 118 13 [1,6,12,8,0,10,9,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step125116 : Forces 14 118 13 [1,6,0,8,12,10,9,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125117 : Forces 14 118 13 [1,6,0,8,0,10,9,11,4,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125118 : Forces 14 118 13 [1,6,0,8,0,10,9,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77168 : Forces 14 118 12 [1,6,0,8,0,10,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125115⟩, True.intro⟩, step125116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125117⟩, step125118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77169 : Forces 14 118 12 [1,6,0,8,0,10,9,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(175,p 0x366ad4356936520e290622394834518828c2),(702,p 0x366ad435692a520e29061e394834518828c2),(176,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125119 : Forces 14 118 13 [1,6,0,8,0,10,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125120 : Forces 14 118 13 [1,6,12,8,0,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step156884 : Forces 14 118 14 [1,6,0,8,12,10,9,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156885 : Forces 14 118 14 [1,6,13,8,12,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step156886 : Forces 14 118 14 [1,6,0,8,12,10,9,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step156887 : Forces 14 118 14 [1,6,0,8,12,10,9,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step125121 : Forces 14 118 13 [1,6,0,8,12,10,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156886⟩, True.intro⟩, step156887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125122 : Forces 14 118 13 [1,6,0,8,0,10,9,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125123 : Forces 14 118 13 [1,6,0,8,0,10,9,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77170 : Forces 14 118 12 [1,6,0,8,0,10,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125120⟩, True.intro⟩, step125121⟩, True.intro⟩, True.intro⟩, step125122⟩, True.intro⟩, step125123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40269 : Forces 14 118 11 [1,6,0,8,0,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77166⟩, True.intro⟩, step77167⟩, True.intro⟩, True.intro⟩, step77168⟩, True.intro⟩, step77169⟩, step77170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77171 : Forces 14 118 12 [1,6,0,8,0,0,9,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77172 : Forces 14 118 12 [1,6,11,8,0,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step77173 : Forces 14 118 12 [1,6,0,8,11,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step125124 : Forces 14 118 13 [1,6,0,8,0,11,9,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125125 : Forces 14 118 13 [1,6,12,8,0,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step125126 : Forces 14 118 13 [1,6,0,8,12,11,9,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step125127 : Forces 14 118 13 [1,6,0,8,0,11,9,10,4,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step156888 : Forces 14 118 14 [1,6,0,8,0,11,9,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step156889 : Forces 14 118 14 [1,6,13,8,0,11,9,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step184395 : Forces 14 118 17 [1,6,0,8,13,11,9,10,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184396 : Forces 14 118 17 [1,6,16,8,13,11,9,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step184397 : Forces 14 118 17 [1,6,0,8,13,11,9,10,4,16,12,3,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step179946 : Forces 14 118 16 [1,6,0,8,13,11,9,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171901 : Forces 14 118 15 [1,6,0,8,13,11,9,10,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179946
  decide +kernel

theorem step156890 : Forces 14 118 14 [1,6,0,8,13,11,9,10,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step171901
  decide +kernel

theorem step156891 : Forces 14 118 14 [1,6,0,8,0,11,9,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125128 : Forces 14 118 13 [1,6,0,8,0,11,9,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step156888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156889⟩, True.intro⟩, step156890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77174 : Forces 14 118 12 [1,6,0,8,0,11,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125125⟩, True.intro⟩, step125126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125127⟩, step125128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77175 : Forces 14 118 12 [1,6,0,8,0,0,9,10,4,11,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a1ab48b5a09a2394834518828c2),(257,p 0xd9ab50d5a499e31482c418820c2),(512,p 0x631818c6)] ?_
  decide +kernel

theorem step77176 : Forces 14 118 12 [1,6,0,8,0,0,9,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40270 : Forces 14 118 11 [1,6,0,8,0,0,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77172⟩, True.intro⟩, step77173⟩, step77174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77175⟩, step77176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40271 : Forces 14 118 11 [1,6,0,8,0,0,9,0,4,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step77177 : Forces 14 118 12 [1,6,0,8,0,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step77178 : Forces 14 118 12 [1,6,11,8,0,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10001 [(769,p 0x6cc52499283913c62902946),(1539,p 0x2e52924c941c79a2948),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step125129 : Forces 14 118 13 [1,6,0,8,11,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125130 : Forces 14 118 13 [1,6,12,8,11,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step171902 : Forces 14 118 15 [1,6,0,8,11,12,9,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171903 : Forces 14 118 15 [1,6,14,8,11,12,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171904 : Forces 14 118 15 [1,6,0,8,11,12,9,14,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step171905 : Forces 14 118 15 [1,6,0,8,11,12,9,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step156892 : Forces 14 118 14 [1,6,0,8,11,12,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171904⟩, True.intro⟩, step171905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125131 : Forces 14 118 13 [1,6,0,8,11,12,9,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156892
  decide +kernel

theorem step171906 : Forces 14 118 15 [1,6,0,8,11,0,9,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171907 : Forces 14 118 15 [1,6,14,8,11,0,9,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step171908 : Forces 14 118 15 [1,6,0,8,11,14,9,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step171909 : Forces 14 118 15 [1,6,0,8,11,0,9,12,4,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step156893 : Forces 14 118 14 [1,6,0,8,11,0,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171907⟩, True.intro⟩, True.intro⟩, step171908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125132 : Forces 14 118 13 [1,6,0,8,11,0,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156893
  decide +kernel

theorem step125133 : Forces 14 118 13 [1,6,0,8,11,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77179 : Forces 14 118 12 [1,6,0,8,11,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125130⟩, True.intro⟩, True.intro⟩, step125131⟩, True.intro⟩, step125132⟩, True.intro⟩, step125133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125134 : Forces 14 118 13 [1,6,0,8,0,11,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125135 : Forces 14 118 13 [1,6,12,8,0,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step125136 : Forces 14 118 13 [1,6,0,8,12,11,9,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171910 : Forces 14 118 15 [1,6,0,8,0,11,9,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step171911 : Forces 14 118 15 [1,6,14,8,0,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step171912 : Forces 14 118 15 [1,6,0,8,14,11,9,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step171913 : Forces 14 118 15 [1,6,0,8,0,11,9,12,4,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step156894 : Forces 14 118 14 [1,6,0,8,0,11,9,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171911⟩, True.intro⟩, step171912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125137 : Forces 14 118 13 [1,6,0,8,0,11,9,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156894
  decide +kernel

theorem step125138 : Forces 14 118 13 [1,6,0,8,0,11,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77180 : Forces 14 118 12 [1,6,0,8,0,11,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125135⟩, True.intro⟩, step125136⟩, True.intro⟩, True.intro⟩, step125137⟩, True.intro⟩, step125138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77181 : Forces 14 118 12 [1,6,0,8,0,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77182 : Forces 14 118 12 [1,6,0,8,0,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40272 : Forces 14 118 11 [1,6,0,8,0,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77178⟩, True.intro⟩, step77179⟩, step77180⟩, True.intro⟩, step77181⟩, True.intro⟩, step77182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21615 : Forces 14 118 10 [1,6,0,8,0,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40267⟩, True.intro⟩, step40268⟩, step40269⟩, True.intro⟩, step40270⟩, True.intro⟩, step40271⟩, step40272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40273 : Forces 14 118 11 [1,6,0,8,0,0,0,9,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step40274 : Forces 14 118 11 [1,6,10,8,0,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 9 [(2,p 0xdaa529229482679a2948),(1,p 0x6d529491e69a2948)] ?_
  decide +kernel

theorem step77183 : Forces 14 118 12 [1,6,0,8,10,0,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step77184 : Forces 14 118 12 [1,6,11,8,10,0,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step77185 : Forces 14 118 12 [1,6,0,8,10,11,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step125139 : Forces 14 118 13 [1,6,0,8,10,0,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125140 : Forces 14 118 13 [1,6,12,8,10,0,11,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step125141 : Forces 14 118 13 [1,6,0,8,10,12,11,9,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520528e34618830c2),(357,p 0xdaa529224318818c2),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step125142 : Forces 14 118 13 [1,6,0,8,10,0,11,9,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step171914 : Forces 14 118 15 [1,6,0,8,10,0,11,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171915 : Forces 14 118 15 [1,6,14,8,10,0,11,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step171916 : Forces 14 118 15 [1,6,0,8,10,14,11,9,4,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step171917 : Forces 14 118 15 [1,6,0,8,10,0,11,9,4,14,12,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step156895 : Forces 14 118 14 [1,6,0,8,10,0,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step171914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171915⟩, True.intro⟩, True.intro⟩, step171916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125143 : Forces 14 118 13 [1,6,0,8,10,0,11,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step156895
  decide +kernel

theorem step77186 : Forces 14 118 12 [1,6,0,8,10,0,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125140⟩, True.intro⟩, True.intro⟩, step125141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125142⟩, step125143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77187 : Forces 14 118 12 [1,6,0,8,10,0,0,9,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x366ad435691ab417548314398834518828c2),(566,p 0x366ad4356916b4154c8314398834518828c2),(188,p 0x366ad4356916b4154c831431882c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77188 : Forces 14 118 12 [1,6,0,8,10,0,0,9,4,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40275 : Forces 14 118 11 [1,6,0,8,10,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77184⟩, True.intro⟩, True.intro⟩, step77185⟩, step77186⟩, True.intro⟩, True.intro⟩, step77187⟩, step77188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77189 : Forces 14 118 12 [1,6,0,8,0,10,0,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step77190 : Forces 14 118 12 [1,6,11,8,0,10,0,9,4,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48d520a9273111ca40c51862883142),(1,p 0x36d9aa48b520a92730f18a40c51852882942),(4,p 0x6d5294914a4131ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step125144 : Forces 14 118 13 [1,6,0,8,11,10,0,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step125145 : Forces 14 118 13 [1,6,12,8,11,10,0,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step125146 : Forces 14 118 13 [1,6,0,8,11,10,12,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125147 : Forces 14 118 13 [1,6,0,8,11,10,0,9,4,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step125148 : Forces 14 118 13 [1,6,0,8,11,10,0,9,4,0,12,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step77191 : Forces 14 118 12 [1,6,0,8,11,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125146⟩, True.intro⟩, True.intro⟩, step125147⟩, step125148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125149 : Forces 14 118 13 [1,6,0,8,0,10,11,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125150 : Forces 14 118 13 [1,6,12,8,0,10,11,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step125151 : Forces 14 118 13 [1,6,0,8,12,10,11,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step125152 : Forces 14 118 13 [1,6,0,8,0,10,11,9,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad2356822394834518828c2),(454,p 0x6cd5a86ad22d6822394834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step171918 : Forces 14 118 15 [1,6,0,8,0,10,11,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step171919 : Forces 14 118 15 [1,6,14,8,0,10,11,9,4,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step171920 : Forces 14 118 15 [1,6,0,8,14,10,11,9,4,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step171921 : Forces 14 118 15 [1,6,0,8,0,10,11,9,4,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step156896 : Forces 14 118 14 [1,6,0,8,0,10,11,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step171918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171919⟩, True.intro⟩, step171920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125153 : Forces 14 118 13 [1,6,0,8,0,10,11,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step156896
  decide +kernel

theorem step77192 : Forces 14 118 12 [1,6,0,8,0,10,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125150⟩, True.intro⟩, step125151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125152⟩, step125153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77193 : Forces 14 118 12 [1,6,0,8,0,10,0,9,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step125154 : Forces 14 118 13 [1,6,0,8,0,10,0,9,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125155 : Forces 14 118 13 [1,6,12,8,0,10,0,9,4,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step125156 : Forces 14 118 13 [1,6,0,8,12,10,0,9,4,0,11,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step179947 : Forces 14 118 16 [1,6,0,8,0,10,12,9,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179948 : Forces 14 118 16 [1,6,15,8,0,10,12,9,4,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step179949 : Forces 14 118 16 [1,6,0,8,15,10,12,9,4,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step179950 : Forces 14 118 16 [1,6,0,8,0,10,12,9,4,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step171922 : Forces 14 118 15 [1,6,0,8,0,10,12,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step179947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179948⟩, True.intro⟩, step179949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156897 : Forces 14 118 14 [1,6,0,8,0,10,12,9,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171922
  decide +kernel

theorem step125157 : Forces 14 118 13 [1,6,0,8,0,10,12,9,4,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step156897
  decide +kernel

theorem step125158 : Forces 14 118 13 [1,6,0,8,0,10,0,9,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77194 : Forces 14 118 12 [1,6,0,8,0,10,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125155⟩, True.intro⟩, step125156⟩, True.intro⟩, step125157⟩, True.intro⟩, True.intro⟩, step125158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40276 : Forces 14 118 11 [1,6,0,8,0,10,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77190⟩, True.intro⟩, step77191⟩, True.intro⟩, step77192⟩, True.intro⟩, True.intro⟩, step77193⟩, step77194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77195 : Forces 14 118 12 [1,6,0,8,0,0,10,9,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step77196 : Forces 14 118 12 [1,6,11,8,0,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step77197 : Forces 14 118 12 [1,6,0,8,11,0,10,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step125159 : Forces 14 118 13 [1,6,0,8,0,11,10,9,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125160 : Forces 14 118 13 [1,6,12,8,0,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step125161 : Forces 14 118 13 [1,6,0,8,12,11,10,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step125162 : Forces 14 118 13 [1,6,0,8,0,11,10,9,4,12,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad2356822394834518828c2),(454,p 0x6cd5a86ad22d6822394834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step171923 : Forces 14 118 15 [1,6,0,8,0,11,10,9,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step171924 : Forces 14 118 15 [1,6,14,8,0,11,10,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step184398 : Forces 14 118 17 [1,6,0,8,14,11,10,9,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184399 : Forces 14 118 17 [1,6,16,8,14,11,10,9,4,0,12,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step184400 : Forces 14 118 17 [1,6,0,8,14,11,10,9,4,16,12,3,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step179951 : Forces 14 118 16 [1,6,0,8,14,11,10,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171925 : Forces 14 118 15 [1,6,0,8,14,11,10,9,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179951
  decide +kernel

theorem step171926 : Forces 14 118 15 [1,6,0,8,0,11,10,9,4,14,12,3,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step156898 : Forces 14 118 14 [1,6,0,8,0,11,10,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step171923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171924⟩, True.intro⟩, step171925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125163 : Forces 14 118 13 [1,6,0,8,0,11,10,9,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step156898
  decide +kernel

theorem step77198 : Forces 14 118 12 [1,6,0,8,0,11,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125160⟩, True.intro⟩, step125161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125162⟩, step125163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77199 : Forces 14 118 12 [1,6,0,8,0,0,10,9,4,11,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a1ab48b5a09a2394834518828c2),(257,p 0xd9ab50d5a499e31482c418820c2),(512,p 0x631818c6)] ?_
  decide +kernel

theorem step125164 : Forces 14 118 13 [1,6,0,8,0,0,10,9,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step125165 : Forces 14 118 13 [1,6,12,8,0,0,10,9,4,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step125166 : Forces 14 118 13 [1,6,0,8,12,0,10,9,4,0,11,3,2] [] Required := by
  refine priced 9997 [(833,p 0xd9aa48c520528e4c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step179952 : Forces 14 118 16 [1,6,0,8,0,12,10,9,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179953 : Forces 14 118 16 [1,6,15,8,0,12,10,9,4,0,11,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step179954 : Forces 14 118 16 [1,6,0,8,15,12,10,9,4,0,11,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step179955 : Forces 14 118 16 [1,6,0,8,0,12,10,9,4,15,11,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step171927 : Forces 14 118 15 [1,6,0,8,0,12,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step179952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179953⟩, True.intro⟩, step179954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156899 : Forces 14 118 14 [1,6,0,8,0,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171927
  decide +kernel

theorem step125167 : Forces 14 118 13 [1,6,0,8,0,12,10,9,4,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step156899
  decide +kernel

theorem step125168 : Forces 14 118 13 [1,6,0,8,0,0,10,9,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77200 : Forces 14 118 12 [1,6,0,8,0,0,10,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125165⟩, True.intro⟩, step125166⟩, step125167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40277 : Forces 14 118 11 [1,6,0,8,0,0,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77196⟩, True.intro⟩, step77197⟩, step77198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77199⟩, step77200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40278 : Forces 14 118 11 [1,6,0,8,0,0,0,9,4,10,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad22d682a9a2394834518828c2),(167,p 0x6cd5a86ad22d682a99a31482c418820c2),(500,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40279 : Forces 14 118 11 [1,6,0,8,0,0,0,9,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21616 : Forces 14 118 10 [1,6,0,8,0,0,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40274⟩, True.intro⟩, step40275⟩, step40276⟩, step40277⟩, True.intro⟩, True.intro⟩, step40278⟩, step40279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21617 : Forces 14 118 10 [1,6,0,8,0,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab50d5a4daaaa2394834518828c2),(658,p 0xd9ab50d5a4aaa99e394834518828c2),(132,p 0xd9ab50b5a4aa689a314824418820c2),(526,p 0x89e318c)] ?_
  decide +kernel

theorem step40280 : Forces 14 118 11 [1,6,0,8,0,0,0,0,4,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step40281 : Forces 14 118 11 [1,6,10,8,0,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x5ca5249a279a2948)] ?_
  decide +kernel

theorem step40282 : Forces 14 118 11 [1,6,0,8,10,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9255344731431882c518828c2),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step77201 : Forces 14 118 12 [1,6,0,8,0,10,0,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step77202 : Forces 14 118 12 [1,6,11,8,0,10,0,0,4,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] ?_
  decide +kernel

theorem step77203 : Forces 14 118 12 [1,6,0,8,11,10,0,0,4,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b354932992730739439c834518828c2),(1,p 0x1b35492a992730739439c834518828c2),(4,p 0x2239ce)] ?_
  decide +kernel

theorem step77204 : Forces 14 118 12 [1,6,0,8,0,10,11,0,4,0,9,3,2] [] Required := by
  refine priced 9999 [(370,p 0x1b35492a4a0e25061e39482c518828c2),(741,p 0x1b35492a4a0e25061e31482c418820c2),(1482,p 0x10840529418c6),(740,p 0x8420294a)] ?_
  decide +kernel

theorem step77205 : Forces 14 118 12 [1,6,0,8,0,10,0,11,4,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b354916a41324e61e31482c418820c2),(3,p 0xe738529418c6)] ?_
  decide +kernel

theorem step77206 : Forces 14 118 12 [1,6,0,8,0,10,0,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step40283 : Forces 14 118 11 [1,6,0,8,0,10,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77202⟩, True.intro⟩, step77203⟩, True.intro⟩, step77204⟩, step77205⟩, True.intro⟩, step77206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77207 : Forces 14 118 12 [1,6,0,8,0,0,10,0,4,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step77208 : Forces 14 118 12 [1,6,11,8,0,0,10,0,4,0,9,3,2] [] Required := by
  refine priced 10001 [(769,p 0x6cc52499283913c62902946),(1539,p 0x2e52924c941c79a2948),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step77209 : Forces 14 118 12 [1,6,0,8,11,0,10,0,4,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731431882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step77210 : Forces 14 118 12 [1,6,0,8,0,11,10,0,4,0,9,3,2] [] Required := by
  refine priced 9999 [(370,p 0x1b35492a4a0e25061e39482c518828c2),(741,p 0x1b35492a4a0e25061e31482c418820c2),(1482,p 0x10840529418c6),(740,p 0x8420294a)] ?_
  decide +kernel

theorem step77211 : Forces 14 118 12 [1,6,0,8,0,0,10,11,4,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40a51c9a239482c518828c2),(1,p 0x1b354918a40a51c99e31482c418820c2),(9,p 0x34529418c6)] ?_
  decide +kernel

theorem step77212 : Forces 14 118 12 [1,6,0,8,0,0,10,0,4,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40284 : Forces 14 118 11 [1,6,0,8,0,0,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step77207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77208⟩, True.intro⟩, step77209⟩, step77210⟩, True.intro⟩, step77211⟩, True.intro⟩, step77212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40285 : Forces 14 118 11 [1,6,0,8,0,0,0,10,4,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40286 : Forces 14 118 11 [1,6,0,8,0,0,0,0,4,10,9,3,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

theorem step21618 : Forces 14 118 10 [1,6,0,8,0,0,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step40280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40281⟩, True.intro⟩, step40282⟩, step40283⟩, step40284⟩, step40285⟩, True.intro⟩, step40286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21619 : Forces 14 118 10 [1,6,0,0,8,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
