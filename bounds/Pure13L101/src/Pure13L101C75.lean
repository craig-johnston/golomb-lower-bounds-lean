import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22935 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22936 : Forces 13 101 9 [1,2,8,0,7,0,0,6,0,0,4,5] [] Required := by
  refine priced 10000 [(455,p 0x32c96941344831468a41852082902),(454,p 0x32b94941344831468a41852082902),(1818,p 0x2e99294113463142108)] ?_
  decide +kernel

theorem step102020 : Forces 13 101 11 [1,2,0,8,7,0,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step102021 : Forces 13 101 11 [1,2,10,8,7,0,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step167897 : Forces 13 101 12 [1,2,0,8,7,10,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167898 : Forces 13 101 12 [1,2,11,8,7,10,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step167899 : Forces 13 101 12 [1,2,0,8,7,10,11,6,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167900 : Forces 13 101 12 [1,2,0,8,7,10,0,6,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step167901 : Forces 13 101 12 [1,2,0,8,7,10,0,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102022 : Forces 13 101 11 [1,2,0,8,7,10,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167899⟩, True.intro⟩, step167900⟩, step167901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167902 : Forces 13 101 12 [1,2,0,8,7,0,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167903 : Forces 13 101 12 [1,2,11,8,7,0,10,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step255160 : Forces 13 101 13 [1,2,0,8,7,11,10,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255161 : Forces 13 101 13 [1,2,12,8,7,11,10,6,0,0,4,5] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step255162 : Forces 13 101 13 [1,2,0,8,7,11,10,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255163 : Forces 13 101 13 [1,2,0,8,7,11,10,6,0,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167904 : Forces 13 101 12 [1,2,0,8,7,11,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255162⟩, step255163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167905 : Forces 13 101 12 [1,2,0,8,7,0,10,6,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step167906 : Forces 13 101 12 [1,2,0,8,7,0,10,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102023 : Forces 13 101 11 [1,2,0,8,7,0,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167903⟩, True.intro⟩, True.intro⟩, step167904⟩, True.intro⟩, True.intro⟩, step167905⟩, step167906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102024 : Forces 13 101 11 [1,2,0,8,7,0,0,6,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step167907 : Forces 13 101 12 [1,2,0,8,7,0,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step167908 : Forces 13 101 12 [1,2,11,8,7,0,0,6,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step255164 : Forces 13 101 13 [1,2,0,8,7,11,0,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step255165 : Forces 13 101 13 [1,2,12,8,7,11,0,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step255166 : Forces 13 101 13 [1,2,0,8,7,11,12,6,0,10,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255167 : Forces 13 101 13 [1,2,0,8,7,11,0,6,12,10,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step167909 : Forces 13 101 12 [1,2,0,8,7,11,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255166⟩, True.intro⟩, step255167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255168 : Forces 13 101 13 [1,2,0,8,7,0,11,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255169 : Forces 13 101 13 [1,2,12,8,7,0,11,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step255170 : Forces 13 101 13 [1,2,0,8,7,12,11,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step255171 : Forces 13 101 13 [1,2,0,8,7,0,11,6,12,10,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167910 : Forces 13 101 12 [1,2,0,8,7,0,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255169⟩, True.intro⟩, True.intro⟩, step255170⟩, True.intro⟩, True.intro⟩, step255171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167911 : Forces 13 101 12 [1,2,0,8,7,0,0,6,11,10,4,5] [] Required := by
  refine priced 9 [(1,p 0x134c831439882c518828c2)] ?_
  decide +kernel

theorem step102025 : Forces 13 101 11 [1,2,0,8,7,0,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step167907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167908⟩, True.intro⟩, True.intro⟩, step167909⟩, step167910⟩, True.intro⟩, step167911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51335 : Forces 13 101 10 [1,2,0,8,7,0,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102021⟩, True.intro⟩, True.intro⟩, step102022⟩, step102023⟩, True.intro⟩, step102024⟩, step102025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22937 : Forces 13 101 9 [1,2,0,8,7,0,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51335
  decide +kernel

theorem step102026 : Forces 13 101 11 [1,2,0,0,7,8,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step102027 : Forces 13 101 11 [1,2,10,0,7,8,0,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step167912 : Forces 13 101 12 [1,2,0,10,7,8,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167913 : Forces 13 101 12 [1,2,11,10,7,8,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step167914 : Forces 13 101 12 [1,2,0,10,7,8,11,6,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step167915 : Forces 13 101 12 [1,2,0,10,7,8,0,6,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step167916 : Forces 13 101 12 [1,2,0,10,7,8,0,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102028 : Forces 13 101 11 [1,2,0,10,7,8,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167914⟩, True.intro⟩, step167915⟩, step167916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167917 : Forces 13 101 12 [1,2,0,0,7,8,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167918 : Forces 13 101 12 [1,2,11,0,7,8,10,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step167919 : Forces 13 101 12 [1,2,0,11,7,8,10,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255172 : Forces 13 101 13 [1,2,0,0,7,8,10,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255173 : Forces 13 101 13 [1,2,12,0,7,8,10,6,11,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255174 : Forces 13 101 13 [1,2,0,12,7,8,10,6,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255175 : Forces 13 101 13 [1,2,0,0,7,8,10,6,11,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167920 : Forces 13 101 12 [1,2,0,0,7,8,10,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step255172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255173⟩, step255174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167921 : Forces 13 101 12 [1,2,0,0,7,8,10,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102029 : Forces 13 101 11 [1,2,0,0,7,8,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167918⟩, step167919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167920⟩, step167921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167922 : Forces 13 101 12 [1,2,0,0,7,8,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167923 : Forces 13 101 12 [1,2,11,0,7,8,0,6,10,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step255176 : Forces 13 101 13 [1,2,0,11,7,8,0,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255177 : Forces 13 101 13 [1,2,12,11,7,8,0,6,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255178 : Forces 13 101 13 [1,2,0,11,7,8,12,6,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255179 : Forces 13 101 13 [1,2,0,11,7,8,0,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167924 : Forces 13 101 12 [1,2,0,11,7,8,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255178⟩, True.intro⟩, True.intro⟩, step255179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255180 : Forces 13 101 13 [1,2,0,0,7,8,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255181 : Forces 13 101 13 [1,2,12,0,7,8,11,6,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255182 : Forces 13 101 13 [1,2,0,12,7,8,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255183 : Forces 13 101 13 [1,2,0,0,7,8,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167925 : Forces 13 101 12 [1,2,0,0,7,8,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255181⟩, step255182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167926 : Forces 13 101 12 [1,2,0,0,7,8,0,6,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102030 : Forces 13 101 11 [1,2,0,0,7,8,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step167922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167923⟩, step167924⟩, True.intro⟩, True.intro⟩, step167925⟩, True.intro⟩, True.intro⟩, step167926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167927 : Forces 13 101 12 [1,2,0,0,7,8,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step167928 : Forces 13 101 12 [1,2,11,0,7,8,0,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step255184 : Forces 13 101 13 [1,2,0,11,7,8,0,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step255185 : Forces 13 101 13 [1,2,12,11,7,8,0,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step255186 : Forces 13 101 13 [1,2,0,11,7,8,12,6,0,10,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255187 : Forces 13 101 13 [1,2,0,11,7,8,0,6,12,10,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step167929 : Forces 13 101 12 [1,2,0,11,7,8,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step255184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255186⟩, True.intro⟩, step255187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167930 : Forces 13 101 12 [1,2,0,0,7,8,11,6,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step255188 : Forces 13 101 13 [1,2,0,0,7,8,0,6,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step255189 : Forces 13 101 13 [1,2,12,0,7,8,0,6,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step255190 : Forces 13 101 13 [1,2,0,12,7,8,0,6,11,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step255191 : Forces 13 101 13 [1,2,0,0,7,8,12,6,11,10,4,5] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step167931 : Forces 13 101 12 [1,2,0,0,7,8,0,6,11,10,4,5] [] Required := by
  refine splitGap ?_ step255188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255189⟩, step255190⟩, True.intro⟩, True.intro⟩, step255191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102031 : Forces 13 101 11 [1,2,0,0,7,8,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step167927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167928⟩, step167929⟩, True.intro⟩, True.intro⟩, step167930⟩, True.intro⟩, step167931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51336 : Forces 13 101 10 [1,2,0,0,7,8,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102027⟩, step102028⟩, True.intro⟩, True.intro⟩, step102029⟩, True.intro⟩, step102030⟩, step102031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22938 : Forces 13 101 9 [1,2,0,0,7,8,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51336
  decide +kernel

theorem step102032 : Forces 13 101 11 [1,2,0,0,7,0,8,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step102033 : Forces 13 101 11 [1,2,10,0,7,0,8,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step167932 : Forces 13 101 12 [1,2,0,10,7,0,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167933 : Forces 13 101 12 [1,2,11,10,7,0,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step255192 : Forces 13 101 13 [1,2,0,10,7,11,8,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step255193 : Forces 13 101 13 [1,2,12,10,7,11,8,6,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255194 : Forces 13 101 13 [1,2,0,10,7,11,8,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step349955 : Forces 13 101 14 [1,2,0,10,7,11,8,6,0,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349956 : Forces 13 101 14 [1,2,13,10,7,11,8,6,0,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349957 : Forces 13 101 14 [1,2,0,10,7,11,8,6,13,12,4,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step255195 : Forces 13 101 13 [1,2,0,10,7,11,8,6,0,12,4,5] [] Required := by
  refine splitGap ?_ step349955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167934 : Forces 13 101 12 [1,2,0,10,7,11,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step255192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255194⟩, step255195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167935 : Forces 13 101 12 [1,2,0,10,7,0,8,6,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step255196 : Forces 13 101 13 [1,2,0,10,7,0,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255197 : Forces 13 101 13 [1,2,12,10,7,0,8,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step255198 : Forces 13 101 13 [1,2,0,10,7,12,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step255199 : Forces 13 101 13 [1,2,0,10,7,0,8,6,12,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167936 : Forces 13 101 12 [1,2,0,10,7,0,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255197⟩, True.intro⟩, True.intro⟩, step255198⟩, True.intro⟩, True.intro⟩, step255199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102034 : Forces 13 101 11 [1,2,0,10,7,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167933⟩, True.intro⟩, True.intro⟩, step167934⟩, True.intro⟩, True.intro⟩, step167935⟩, step167936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167937 : Forces 13 101 12 [1,2,0,0,7,10,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167938 : Forces 13 101 12 [1,2,11,0,7,10,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167939 : Forces 13 101 12 [1,2,0,11,7,10,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step167940 : Forces 13 101 12 [1,2,0,0,7,10,8,6,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step255200 : Forces 13 101 13 [1,2,0,0,7,10,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step255201 : Forces 13 101 13 [1,2,12,0,7,10,8,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349958 : Forces 13 101 14 [1,2,0,12,7,10,8,6,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349959 : Forces 13 101 14 [1,2,13,12,7,10,8,6,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349960 : Forces 13 101 14 [1,2,0,12,7,10,8,6,13,11,4,5] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step255202 : Forces 13 101 13 [1,2,0,12,7,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step349958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255203 : Forces 13 101 13 [1,2,0,0,7,10,8,6,12,11,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step167941 : Forces 13 101 12 [1,2,0,0,7,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step255200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255201⟩, step255202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102035 : Forces 13 101 11 [1,2,0,0,7,10,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step167937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167938⟩, step167939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167940⟩, step167941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167942 : Forces 13 101 12 [1,2,0,0,7,0,8,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step167943 : Forces 13 101 12 [1,2,11,0,7,0,8,6,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step255204 : Forces 13 101 13 [1,2,0,11,7,0,8,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255205 : Forces 13 101 13 [1,2,12,11,7,0,8,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255206 : Forces 13 101 13 [1,2,0,11,7,12,8,6,10,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255207 : Forces 13 101 13 [1,2,0,11,7,0,8,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167944 : Forces 13 101 12 [1,2,0,11,7,0,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255205⟩, True.intro⟩, True.intro⟩, step255206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255208 : Forces 13 101 13 [1,2,0,0,7,11,8,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255209 : Forces 13 101 13 [1,2,12,0,7,11,8,6,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255210 : Forces 13 101 13 [1,2,0,12,7,11,8,6,10,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255211 : Forces 13 101 13 [1,2,0,0,7,11,8,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step167945 : Forces 13 101 12 [1,2,0,0,7,11,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step255208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255209⟩, step255210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167946 : Forces 13 101 12 [1,2,0,0,7,0,8,6,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step102036 : Forces 13 101 11 [1,2,0,0,7,0,8,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step167942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167943⟩, step167944⟩, True.intro⟩, step167945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102037 : Forces 13 101 11 [1,2,0,0,7,0,8,6,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51337 : Forces 13 101 10 [1,2,0,0,7,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step102032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102033⟩, step102034⟩, True.intro⟩, step102035⟩, True.intro⟩, True.intro⟩, step102036⟩, step102037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22939 : Forces 13 101 9 [1,2,0,0,7,0,8,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51337
  decide +kernel

theorem step102038 : Forces 13 101 11 [1,2,0,0,7,0,0,6,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step102039 : Forces 13 101 11 [1,2,10,0,7,0,0,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step102040 : Forces 13 101 11 [1,2,0,10,7,0,0,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step167947 : Forces 13 101 12 [1,2,0,0,7,10,0,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167948 : Forces 13 101 12 [1,2,11,0,7,10,0,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step167949 : Forces 13 101 12 [1,2,0,11,7,10,0,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step167950 : Forces 13 101 12 [1,2,0,0,7,10,11,6,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167951 : Forces 13 101 12 [1,2,0,0,7,10,0,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step102041 : Forces 13 101 11 [1,2,0,0,7,10,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step167947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167948⟩, step167949⟩, True.intro⟩, True.intro⟩, step167950⟩, True.intro⟩, True.intro⟩, step167951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167952 : Forces 13 101 12 [1,2,0,0,7,0,10,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step167953 : Forces 13 101 12 [1,2,11,0,7,0,10,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step167954 : Forces 13 101 12 [1,2,0,11,7,0,10,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step255212 : Forces 13 101 13 [1,2,0,0,7,11,10,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255213 : Forces 13 101 13 [1,2,12,0,7,11,10,6,8,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255214 : Forces 13 101 13 [1,2,0,12,7,11,10,6,8,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step255215 : Forces 13 101 13 [1,2,0,0,7,11,10,6,8,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step167955 : Forces 13 101 12 [1,2,0,0,7,11,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step255212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255213⟩, step255214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167956 : Forces 13 101 12 [1,2,0,0,7,0,10,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step102042 : Forces 13 101 11 [1,2,0,0,7,0,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step167952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167953⟩, step167954⟩, True.intro⟩, step167955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102043 : Forces 13 101 11 [1,2,0,0,7,0,0,6,8,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51338 : Forces 13 101 10 [1,2,0,0,7,0,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step102038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102039⟩, step102040⟩, True.intro⟩, step102041⟩, step102042⟩, True.intro⟩, True.intro⟩, step102043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22940 : Forces 13 101 9 [1,2,0,0,7,0,0,6,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51338
  decide +kernel

theorem step102044 : Forces 13 101 11 [1,2,0,0,7,0,0,6,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step102045 : Forces 13 101 11 [1,2,10,0,7,0,0,6,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step102046 : Forces 13 101 11 [1,2,0,10,7,0,0,6,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step102047 : Forces 13 101 11 [1,2,0,0,7,10,0,6,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step167957 : Forces 13 101 12 [1,2,0,0,7,0,10,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step167958 : Forces 13 101 12 [1,2,11,0,7,0,10,6,0,8,4,5] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831468a41852082902),(715,p 0x1294863182108),(2857,p 0x63182108),(714,p 0x318c)] ?_
  decide +kernel

theorem step349961 : Forces 13 101 14 [1,2,0,11,7,0,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349962 : Forces 13 101 14 [1,2,13,11,7,0,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step404360 : Forces 13 101 15 [1,2,0,11,7,13,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404361 : Forces 13 101 15 [1,2,14,11,7,13,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404362 : Forces 13 101 15 [1,2,0,11,7,13,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step349963 : Forces 13 101 14 [1,2,0,11,7,13,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349964 : Forces 13 101 14 [1,2,0,11,7,0,10,6,13,8,4,5] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step255216 : Forces 13 101 13 [1,2,0,11,7,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step349961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349962⟩, True.intro⟩, True.intro⟩, step349963⟩, True.intro⟩, True.intro⟩, step349964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167959 : Forces 13 101 12 [1,2,0,11,7,0,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255216
  decide +kernel

theorem step349965 : Forces 13 101 14 [1,2,0,0,7,11,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349966 : Forces 13 101 14 [1,2,13,0,7,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step404363 : Forces 13 101 15 [1,2,0,13,7,11,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404364 : Forces 13 101 15 [1,2,14,13,7,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404365 : Forces 13 101 15 [1,2,0,13,7,11,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step349967 : Forces 13 101 14 [1,2,0,13,7,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step404363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349968 : Forces 13 101 14 [1,2,0,0,7,11,10,6,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step255217 : Forces 13 101 13 [1,2,0,0,7,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step349965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349966⟩, step349967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167960 : Forces 13 101 12 [1,2,0,0,7,11,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255217
  decide +kernel

theorem step167961 : Forces 13 101 12 [1,2,0,0,7,0,10,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step102048 : Forces 13 101 11 [1,2,0,0,7,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step167957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167958⟩, step167959⟩, True.intro⟩, step167960⟩, True.intro⟩, True.intro⟩, step167961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102049 : Forces 13 101 11 [1,2,0,0,7,0,0,6,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step51339 : Forces 13 101 10 [1,2,0,0,7,0,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step102044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102045⟩, step102046⟩, True.intro⟩, step102047⟩, step102048⟩, True.intro⟩, step102049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22941 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51339
  decide +kernel

theorem step10656 : Forces 13 101 8 [1,2,0,0,7,0,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step22935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22936⟩, step22937⟩, True.intro⟩, step22938⟩, step22939⟩, True.intro⟩, step22940⟩, step22941⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
