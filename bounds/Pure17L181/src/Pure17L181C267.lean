import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77168 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,13,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step77169 : Forces 17 181 15 [1,3,8,14,0,6,0,9,0,10,13,0,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x86184d62c6b1464b4a0a92730f18a40c51862883142),(666,p 0x216db318b2a4a50448398314a),(667,p 0x85b64c62c5252447398314a)] ?_
  decide +kernel

theorem step77170 : Forces 17 181 15 [1,3,8,0,14,6,0,9,0,10,13,0,0,0,5,2] [] Required := by
  refine priced 9998 [(36,p 0x86185062c731464c4a0b96730a39489041872083902),(180,p 0x86185062c6b1464c4a0b94730939478c41862083102),(539,p 0x86184e62c6b1464b4a0a94730839478c41862083102),(972,p 0x3ed98c6094a439ce),(36,p 0x1d6cc63039ce)] ?_
  decide +kernel

theorem step77171 : Forces 17 181 15 [1,3,8,0,0,6,14,9,0,10,13,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step77172 : Forces 17 181 15 [1,3,8,0,0,6,0,9,14,10,13,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step96200 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step96201 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,13,14,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step96202 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,13,14,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x430a0d60e6ac6b5464b4a0a94730839478c41862083102),(1539,p 0xe9ad6894a439ce)] ?_
  decide +kernel

theorem step121323 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,13,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step121324 : Forces 17 181 17 [1,3,8,16,0,6,15,9,0,10,13,14,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step121325 : Forces 17 181 17 [1,3,8,0,16,6,15,9,0,10,13,14,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step121326 : Forces 17 181 17 [1,3,8,0,0,6,15,9,16,10,13,14,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x218506b0735635aa2278c41862083102),(1579,p 0x216cd6b06922106)] ?_
  decide +kernel

theorem step121327 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,13,14,16,0,5,2] [] Required := by
  refine collision 5 8 11 13 30 ?_
  decide +kernel

theorem step121328 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,13,14,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96203 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,13,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step121323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121324⟩, step121325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121327⟩, step121328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96204 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,13,14,0,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x10c2835839ab1ad51728e62268c41862083102),(606,p 0x10c2835839ab1ad51528e62268c41862083102),(151,p 0x42f9ad61120e61a48841842082102),(303,p 0x109ad6911ce61a2108),(758,p 0x74d6b439ce)] ?_
  decide +kernel

theorem step121329 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,14,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121330 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,13,14,15,0,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step121331 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,13,14,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step150994 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,13,14,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step150995 : Forces 17 181 18 [1,3,8,17,0,6,16,9,0,10,13,14,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step150996 : Forces 17 181 18 [1,3,8,0,17,6,16,9,0,10,13,14,15,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step150997 : Forces 17 181 18 [1,3,8,0,0,6,16,9,17,10,13,14,15,0,5,2] [] Required := by
  refine collision 6 9 10 13 42 ?_
  decide +kernel

theorem step150998 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,13,14,15,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step121332 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,13,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step150994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150995⟩, step150996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150999 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,13,14,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step151000 : Forces 17 181 18 [1,3,8,17,0,6,0,9,16,10,13,14,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step151001 : Forces 17 181 18 [1,3,8,0,17,6,0,9,16,10,13,14,15,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151002 : Forces 17 181 18 [1,3,8,0,0,6,17,9,16,10,13,14,15,0,5,2] [] Required := by
  refine collision 6 9 10 13 42 ?_
  decide +kernel

theorem step151003 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,13,14,15,17,5,2] [] Required := by
  refine collision 8 11 12 16 39 ?_
  decide +kernel

theorem step121333 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,13,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step150999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151000⟩, step151001⟩, True.intro⟩, step151002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121334 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,14,15,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96205 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step121329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121330⟩, step121331⟩, True.intro⟩, step121332⟩, True.intro⟩, step121333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121335 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step121336 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,13,14,0,15,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step121337 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,13,14,0,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step121338 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,13,14,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step121339 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,13,14,0,15,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835839ab1ad51528e62268c41862083102),(333,p 0x109ad61120e61a48841842082102),(667,p 0x1ad6911ce61a2108)] ?_
  decide +kernel

theorem step151004 : Forces 17 181 18 [1,3,8,0,0,6,0,9,0,10,13,14,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step151005 : Forces 17 181 18 [1,3,8,17,0,6,0,9,0,10,13,14,16,15,5,2] [] Required := by
  refine priced 10005 [(556,p 0x64b4a0a92731118a40c51862883142),(1111,p 0xa94941120e61a2948)] ?_
  decide +kernel

theorem step151006 : Forces 17 181 18 [1,3,8,0,17,6,0,9,0,10,13,14,16,15,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151007 : Forces 17 181 18 [1,3,8,0,0,6,17,9,0,10,13,14,16,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step151008 : Forces 17 181 18 [1,3,8,0,0,6,0,9,17,10,13,14,16,15,5,2] [] Required := by
  refine collision 7 10 12 15 36 ?_
  decide +kernel

theorem step121340 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,14,16,15,5,2] [] Required := by
  refine splitGap ?_ step151004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151005⟩, step151006⟩, True.intro⟩, step151007⟩, True.intro⟩, step151008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96206 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step121335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121336⟩, step121337⟩, True.intro⟩, step121338⟩, True.intro⟩, step121339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77173 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,13,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step96200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96201⟩, step96202⟩, True.intro⟩, step96203⟩, True.intro⟩, step96204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96205⟩, step96206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96207 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step96208 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,13,0,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step96209 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,13,0,14,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42839a84e62c6b1464b4a0a94730839478c41862083102),(1539,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step121341 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,13,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step121342 : Forces 17 181 17 [1,3,8,16,0,6,15,9,0,10,13,0,14,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step121343 : Forces 17 181 17 [1,3,8,0,16,6,15,9,0,10,13,0,14,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0e6a1398b1ac5192d2814938a49878c41862083102),(370,p 0x41ce18c6094a42108),(1482,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step151009 : Forces 17 181 18 [1,3,8,0,0,6,15,9,16,10,13,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step151010 : Forces 17 181 18 [1,3,8,17,0,6,15,9,16,10,13,0,14,0,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step151011 : Forces 17 181 18 [1,3,8,0,17,6,15,9,16,10,13,0,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151012 : Forces 17 181 18 [1,3,8,0,0,6,15,9,16,10,13,17,14,0,5,2] [] Required := by
  refine collision 5 8 10 12 30 ?_
  decide +kernel

theorem step151013 : Forces 17 181 18 [1,3,8,0,0,6,15,9,16,10,13,0,14,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step121344 : Forces 17 181 17 [1,3,8,0,0,6,15,9,16,10,13,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step151009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151010⟩, step151011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151012⟩, True.intro⟩, step151013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121345 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,13,16,14,0,5,2] [] Required := by
  refine collision 5 8 11 13 30 ?_
  decide +kernel

theorem step121346 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,13,0,14,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96210 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,13,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step121341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121342⟩, step121343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121344⟩, True.intro⟩, True.intro⟩, step121345⟩, True.intro⟩, step121346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121347 : Forces 17 181 17 [1,3,8,0,0,6,0,9,15,10,13,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step121348 : Forces 17 181 17 [1,3,8,16,0,6,0,9,15,10,13,0,14,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step121349 : Forces 17 181 17 [1,3,8,0,16,6,0,9,15,10,13,0,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6a1358b1ac50c624a94730839468c41862083102),(1667,p 0x1ce70c63039ce)] ?_
  decide +kernel

theorem step121350 : Forces 17 181 17 [1,3,8,0,0,6,16,9,15,10,13,0,14,0,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step151014 : Forces 17 181 18 [1,3,8,0,0,6,0,9,15,10,13,16,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step151015 : Forces 17 181 18 [1,3,8,17,0,6,0,9,15,10,13,16,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step151016 : Forces 17 181 18 [1,3,8,0,17,6,0,9,15,10,13,16,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151017 : Forces 17 181 18 [1,3,8,0,0,6,17,9,15,10,13,16,14,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step151018 : Forces 17 181 18 [1,3,8,0,0,6,0,9,15,10,13,16,14,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step121351 : Forces 17 181 17 [1,3,8,0,0,6,0,9,15,10,13,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step151014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151015⟩, step151016⟩, True.intro⟩, step151017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121352 : Forces 17 181 17 [1,3,8,0,0,6,0,9,15,10,13,0,14,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96211 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,13,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step121347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121348⟩, step121349⟩, True.intro⟩, step121350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121351⟩, True.intro⟩, step121352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121353 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,15,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121354 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,13,15,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step121355 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,13,15,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step151019 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,13,15,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151020 : Forces 17 181 18 [1,3,8,17,0,6,16,9,0,10,13,15,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step151021 : Forces 17 181 18 [1,3,8,0,17,6,16,9,0,10,13,15,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151022 : Forces 17 181 18 [1,3,8,0,0,6,16,9,17,10,13,15,14,0,5,2] [] Required := by
  refine collision 6 9 10 13 42 ?_
  decide +kernel

theorem step151023 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,13,15,14,17,5,2] [] Required := by
  refine collision 5 7 13 15 22 ?_
  decide +kernel

theorem step121356 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,13,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step151019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151020⟩, step151021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151024 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,13,15,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step151025 : Forces 17 181 18 [1,3,8,17,0,6,0,9,16,10,13,15,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step151026 : Forces 17 181 18 [1,3,8,0,17,6,0,9,16,10,13,15,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151027 : Forces 17 181 18 [1,3,8,0,0,6,17,9,16,10,13,15,14,0,5,2] [] Required := by
  refine collision 6 9 10 13 42 ?_
  decide +kernel

theorem step151028 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,13,15,14,17,5,2] [] Required := by
  refine collision 9 12 12 16 38 ?_
  decide +kernel

theorem step121357 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,13,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step151024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151025⟩, step151026⟩, True.intro⟩, step151027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121358 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,15,14,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step96212 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step121353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121354⟩, step121355⟩, True.intro⟩, step121356⟩, True.intro⟩, step121357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121359 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,0,14,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step121360 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,13,0,14,15,5,2] [] Required := by
  refine priced 5002 [(278,p 0x84d62c6b145cb4a0a92731118a40c51862883142),(833,p 0x318c2a4a50447398314a)] ?_
  decide +kernel

theorem step121361 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,13,0,14,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step121362 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,13,0,14,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step121363 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,13,0,14,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x427316358a18c49528e62268c41862083102),(1,p 0xd98c59120e61a48841842082102),(2,p 0x18c60739c294a)] ?_
  decide +kernel

theorem step121364 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,16,14,15,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step96213 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step121359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121360⟩, step121361⟩, True.intro⟩, step121362⟩, True.intro⟩, step121363⟩, True.intro⟩, True.intro⟩, step121364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77174 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,13,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step96207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96208⟩, step96209⟩, True.intro⟩, step96210⟩, True.intro⟩, step96211⟩, True.intro⟩, True.intro⟩, step96212⟩, True.intro⟩, step96213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96214 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e62678c41862083102),(4,p 0x430a0c58d628c96941728e62278c41862083102),(12,p 0x4309cc58d628c96941524e62278c41852082902),(8,p 0x42d98c58c628b94941320e61e58841842082102),(4,p 0x6d9318b1494911ce61a2108),(2,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step96215 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,13,0,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step96216 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,13,0,0,14,5,2] [] Required := by
  refine collision 4 6 13 16 21 ?_
  decide +kernel

theorem step96217 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,13,0,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step96218 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,13,0,0,14,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x42d98c59120e61a58841842082102),(714,p 0x36c98c5911ce61a2108),(2143,p 0x3663181ce71a2108)] ?_
  decide +kernel

theorem step121365 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step121366 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,13,15,0,14,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step121367 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,13,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step121368 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,13,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step121369 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,13,15,0,14,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835839ab1ad51528e62268c41862083102),(333,p 0x109ad61120e61a48841842082102),(667,p 0x1ad6911ce61a2108)] ?_
  decide +kernel

theorem step151029 : Forces 17 181 18 [1,3,8,0,0,6,0,9,0,10,13,15,16,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step151030 : Forces 17 181 18 [1,3,8,17,0,6,0,9,0,10,13,15,16,14,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step151031 : Forces 17 181 18 [1,3,8,0,17,6,0,9,0,10,13,15,16,14,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151032 : Forces 17 181 18 [1,3,8,0,0,6,17,9,0,10,13,15,16,14,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step151033 : Forces 17 181 18 [1,3,8,0,0,6,0,9,17,10,13,15,16,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a48841842082102)] ?_
  decide +kernel

theorem step121370 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,13,15,16,14,5,2] [] Required := by
  refine splitGap ?_ step151029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151030⟩, step151031⟩, True.intro⟩, step151032⟩, True.intro⟩, step151033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96219 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step121365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121366⟩, step121367⟩, True.intro⟩, step121368⟩, True.intro⟩, step121369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96220 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,13,0,15,14,5,2] [] Required := by
  refine priced 10005 [(541,p 0x109cc58d628c96941524e62268c41862083102),(540,p 0x6cc62ca94941120e61a48841842082102),(270,p 0x6cc62ca92941120e61a48841842082102),(271,p 0x318c12948f1ce61a2108),(1351,p 0x318c12948739c294a)] ?_
  decide +kernel

theorem step77175 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,13,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step96214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96215⟩, step96216⟩, True.intro⟩, step96217⟩, True.intro⟩, step96218⟩, True.intro⟩, True.intro⟩, step96219⟩, step96220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60578 : Forces 17 181 14 [1,3,8,0,0,6,0,9,0,10,13,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step77168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77169⟩, step77170⟩, True.intro⟩, step77171⟩, True.intro⟩, step77172⟩, True.intro⟩, True.intro⟩, step77173⟩, step77174⟩, step77175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77176 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step77177 : Forces 17 181 15 [1,3,8,14,0,6,0,9,0,10,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step77178 : Forces 17 181 15 [1,3,8,0,14,6,0,9,0,10,0,13,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x86141ac366ad464b4a0a94730939478c41862083102),(769,p 0x1f35ad16b5894a439ce),(1539,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step77179 : Forces 17 181 15 [1,3,8,0,0,6,14,9,0,10,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x86141ac3a6ad464b4a0524e29262278c41862083102),(588,p 0x85d35ac325ad45494a06922106),(589,p 0x85b35ac325ad45494a06922106),(588,p 0xd6b45ad6)] ?_
  decide +kernel

theorem step77180 : Forces 17 181 15 [1,3,8,0,0,6,0,9,14,10,0,13,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(715,p 0x85d35ac325ad44483986922106)] ?_
  decide +kernel

theorem step96221 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,14,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step96222 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,14,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step96223 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,14,13,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x430a0d60e6ac6b5464b4a0a94730839478c41862083102),(1539,p 0xe9ad6894a439ce)] ?_
  decide +kernel

theorem step96224 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,14,13,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step96225 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,14,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step121371 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,14,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121372 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,14,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step121373 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,14,13,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step151034 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,14,13,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151035 : Forces 17 181 18 [1,3,8,17,0,6,16,9,0,10,14,13,15,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151036 : Forces 17 181 18 [1,3,8,0,17,6,16,9,0,10,14,13,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc1ce5992d2814938a49868c41862083102),(834,p 0xe7384a52)] ?_
  decide +kernel

theorem step151037 : Forces 17 181 18 [1,3,8,0,0,6,16,9,17,10,14,13,15,0,5,2] [] Required := by
  refine collision 6 9 10 13 42 ?_
  decide +kernel

theorem step151038 : Forces 17 181 18 [1,3,8,0,0,6,16,9,0,10,14,13,15,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step121374 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step151034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151035⟩, step151036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121375 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,14,13,15,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc1ce59528e62268c41862083102),(1667,p 0xe73839ce)] ?_
  decide +kernel

theorem step151039 : Forces 17 181 18 [1,3,8,0,0,6,0,9,0,10,14,13,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step151040 : Forces 17 181 18 [1,3,8,17,0,6,0,9,0,10,14,13,15,16,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step151041 : Forces 17 181 18 [1,3,8,0,17,6,0,9,0,10,14,13,15,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step151042 : Forces 17 181 18 [1,3,8,0,0,6,17,9,0,10,14,13,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step151043 : Forces 17 181 18 [1,3,8,0,0,6,0,9,17,10,14,13,15,16,5,2] [] Required := by
  refine collision 7 10 12 15 36 ?_
  decide +kernel

theorem step121376 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,14,13,15,16,5,2] [] Required := by
  refine splitGap ?_ step151039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151040⟩, step151041⟩, True.intro⟩, step151042⟩, True.intro⟩, step151043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96226 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,14,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step121371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121372⟩, step121373⟩, True.intro⟩, step121374⟩, True.intro⟩, step121375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121377 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,14,13,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step121378 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,14,13,0,15,5,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step121379 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,14,13,0,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step121380 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,14,13,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step151044 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,14,13,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e62678c41862083102),(4,p 0x42835841ab1ad51728e62278c41862083102),(12,p 0x42835839ab1ad51524e62278c41852082902),(8,p 0x109ad61320e61e58841842082102),(4,p 0x1ad6911ce61a2108),(2,p 0x6b5a1ce7162108)] ?_
  decide +kernel

theorem step151045 : Forces 17 181 18 [1,3,8,17,0,6,0,9,16,10,14,13,0,15,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step151046 : Forces 17 181 18 [1,3,8,0,17,6,0,9,16,10,14,13,0,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac1cd58d6a8a94730839468c41862083102),(1,p 0x6b5a4473982108)] ?_
  decide +kernel

theorem step151047 : Forces 17 181 18 [1,3,8,0,0,6,17,9,16,10,14,13,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step151048 : Forces 17 181 18 [1,3,8,0,0,6,0,9,16,10,14,13,17,15,5,2] [] Required := by
  refine collision 9 12 12 15 37 ?_
  decide +kernel

theorem step121381 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,14,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step151044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151045⟩, step151046⟩, True.intro⟩, step151047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151049 : Forces 17 181 18 [1,3,8,0,0,6,0,9,0,10,14,13,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step151050 : Forces 17 181 18 [1,3,8,17,0,6,0,9,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step170704 : Forces 17 181 19 [1,3,8,0,17,6,0,9,0,10,14,13,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step170705 : Forces 17 181 19 [1,3,8,18,17,6,0,9,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 2 6 11 15 49 ?_
  decide +kernel

theorem step170706 : Forces 17 181 19 [1,3,8,0,17,6,18,9,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step170707 : Forces 17 181 19 [1,3,8,0,17,6,0,9,18,10,14,13,16,15,5,2] [] Required := by
  refine collision 7 11 11 16 51 ?_
  decide +kernel

theorem step151051 : Forces 17 181 18 [1,3,8,0,17,6,0,9,0,10,14,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step170704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170705⟩, True.intro⟩, True.intro⟩, step170706⟩, True.intro⟩, step170707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170708 : Forces 17 181 19 [1,3,8,0,0,6,17,9,0,10,14,13,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e29262678c41862083102),(4,p 0x64b4a05a4e29262278c41862083102),(12,p 0x64b4a0524e25262278c41852082902),(8,p 0x2e525025271e58841842082102),(4,p 0x29291a2108),(2,p 0x2529162108)] ?_
  decide +kernel

theorem step170709 : Forces 17 181 19 [1,3,8,18,0,6,17,9,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step170710 : Forces 17 181 19 [1,3,8,0,18,6,17,9,0,10,14,13,16,15,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step170711 : Forces 17 181 19 [1,3,8,0,0,6,17,9,18,10,14,13,16,15,5,2] [] Required := by
  refine collision 7 11 11 16 51 ?_
  decide +kernel

theorem step151052 : Forces 17 181 18 [1,3,8,0,0,6,17,9,0,10,14,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step170708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170709⟩, step170710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151053 : Forces 17 181 18 [1,3,8,0,0,6,0,9,17,10,14,13,16,15,5,2] [] Required := by
  refine collision 7 10 12 15 36 ?_
  decide +kernel

theorem step121382 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,14,13,16,15,5,2] [] Required := by
  refine splitGap ?_ step151049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151050⟩, step151051⟩, True.intro⟩, step151052⟩, True.intro⟩, step151053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96227 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,14,13,0,15,5,2] [] Required := by
  refine splitGap ?_ step121377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121378⟩, step121379⟩, True.intro⟩, step121380⟩, True.intro⟩, step121381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77181 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,14,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step96221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96222⟩, step96223⟩, True.intro⟩, step96224⟩, True.intro⟩, step96225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96226⟩, step96227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96228 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,0,13,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8c98941728e62678c41862083102),(4,p 0x850734839884d5a8c96941728e62278c41862083102),(12,p 0x850734839874d5a8c96941524e62278c41852082902),(8,p 0x42839a64c5a8b94941320e61e58841842082102),(4,p 0x20e7192d6a1494911ce61a2108),(2,p 0x20e70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step96229 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,0,13,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step96230 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(834,p 0x39ce16b5894a439ce),(833,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121383 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,0,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step121384 : Forces 17 181 17 [1,3,8,16,0,6,15,9,0,10,0,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121385 : Forces 17 181 17 [1,3,8,0,16,6,15,9,0,10,0,13,14,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0e690730e9ab5192d2814938949878c41862083102),(2308,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step121386 : Forces 17 181 17 [1,3,8,0,0,6,15,9,16,10,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839874d5a862d22d682268c41862083102),(1667,p 0xe7385ad6)] ?_
  decide +kernel

theorem step151054 : Forces 17 181 18 [1,3,8,0,0,6,15,9,0,10,16,13,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151055 : Forces 17 181 18 [1,3,8,17,0,6,15,9,0,10,16,13,14,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step151056 : Forces 17 181 18 [1,3,8,0,17,6,15,9,0,10,16,13,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc1ce5992d2814938a49868c41862083102),(834,p 0xe7384a52)] ?_
  decide +kernel

theorem step151057 : Forces 17 181 18 [1,3,8,0,0,6,15,9,17,10,16,13,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 27 ?_
  decide +kernel

theorem step151058 : Forces 17 181 18 [1,3,8,0,0,6,15,9,0,10,16,13,14,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step121387 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,16,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step151054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151055⟩, step151056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121388 : Forces 17 181 17 [1,3,8,0,0,6,15,9,0,10,0,13,14,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step96231 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step121383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121384⟩, step121385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121386⟩, True.intro⟩, step121387⟩, True.intro⟩, True.intro⟩, step121388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96232 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,0,13,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a41cc3a6ad4316916b41528e62268c41862083102),(1667,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step121389 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,15,13,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step121390 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,15,13,14,0,5,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step121391 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,15,13,14,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a94730839468c41862083102),(834,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step121392 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,15,13,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step121393 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,15,13,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step151059 : Forces 17 181 18 [1,3,8,0,0,6,0,9,0,10,15,13,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0xc98941728e62678c41862083102),(4,p 0xc96941728e62278c41862083102),(12,p 0xc96941524e62278c41852082902),(8,p 0xb94941320e61e58841842082102),(4,p 0x1494911ce61a2108),(2,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step151060 : Forces 17 181 18 [1,3,8,17,0,6,0,9,0,10,15,13,14,16,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step151061 : Forces 17 181 18 [1,3,8,0,17,6,0,9,0,10,15,13,14,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step151062 : Forces 17 181 18 [1,3,8,0,0,6,17,9,0,10,15,13,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step151063 : Forces 17 181 18 [1,3,8,0,0,6,0,9,17,10,15,13,14,16,5,2] [] Required := by
  refine collision 8 10 11 13 27 ?_
  decide +kernel

theorem step121394 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,15,13,14,16,5,2] [] Required := by
  refine splitGap ?_ step151059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151060⟩, step151061⟩, True.intro⟩, step151062⟩, True.intro⟩, step151063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96233 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,15,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step121389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121390⟩, step121391⟩, True.intro⟩, step121392⟩, True.intro⟩, step121393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96234 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,0,13,14,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x74d5a8c96941528e62268c41862083102),(1,p 0x64b5a8a92941120e61a48841842082102),(2,p 0x2d6b12948739c294a)] ?_
  decide +kernel

theorem step77182 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,0,13,14,0,5,2] [] Required := by
  refine splitGap ?_ step96228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96229⟩, step96230⟩, True.intro⟩, step96231⟩, True.intro⟩, step96232⟩, True.intro⟩, step96233⟩, True.intro⟩, True.intro⟩, step96234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96235 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,0,13,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step96236 : Forces 17 181 16 [1,3,8,15,0,6,0,9,0,10,0,13,0,14,5,2] [] Required := by
  refine priced 9998 [(526,p 0x2141ac366ad464b4a0a9473111ca40c51862883142),(1053,p 0x3a6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step96237 : Forces 17 181 16 [1,3,8,0,15,6,0,9,0,10,0,13,0,14,5,2] [] Required := by
  refine collision 4 6 13 16 21 ?_
  decide +kernel

theorem step96238 : Forces 17 181 16 [1,3,8,0,0,6,15,9,0,10,0,13,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step96239 : Forces 17 181 16 [1,3,8,0,0,6,0,9,15,10,0,13,0,14,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac3a6ad4316916b41528e62268c41862083102),(333,p 0x84d6b0c96b51120e61a48841842082102),(667,p 0xd6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step121395 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,15,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step121396 : Forces 17 181 17 [1,3,8,16,0,6,0,9,0,10,15,13,0,14,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step121397 : Forces 17 181 17 [1,3,8,0,16,6,0,9,0,10,15,13,0,14,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d60e6ac6b5464b4a0a94730839468c41862083102),(769,p 0xd6b44a523c73982108),(770,p 0x1ad6894a439ce)] ?_
  decide +kernel

theorem step121398 : Forces 17 181 17 [1,3,8,0,0,6,16,9,0,10,15,13,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step121399 : Forces 17 181 17 [1,3,8,0,0,6,0,9,16,10,15,13,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step121400 : Forces 17 181 17 [1,3,8,0,0,6,0,9,0,10,15,13,16,14,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(833,p 0xa94941120e61a48841842082102),(1111,p 0x12948739c294a),(556,p 0x739c294a)] ?_
  decide +kernel

theorem step96240 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,15,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step121395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121396⟩, step121397⟩, True.intro⟩, step121398⟩, True.intro⟩, step121399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96241 : Forces 17 181 16 [1,3,8,0,0,6,0,9,0,10,0,13,15,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x74d5a8c96941528e62268c41862083102),(1,p 0x64b5a8a92941120e61a48841842082102),(2,p 0x2d6b12948739c294a)] ?_
  decide +kernel

theorem step77183 : Forces 17 181 15 [1,3,8,0,0,6,0,9,0,10,0,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step96235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96236⟩, step96237⟩, True.intro⟩, step96238⟩, True.intro⟩, step96239⟩, True.intro⟩, step96240⟩, True.intro⟩, step96241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60579 : Forces 17 181 14 [1,3,8,0,0,6,0,9,0,10,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step77176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77177⟩, step77178⟩, True.intro⟩, step77179⟩, True.intro⟩, step77180⟩, True.intro⟩, step77181⟩, True.intro⟩, step77182⟩, step77183⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
